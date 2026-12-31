//! Payments to hybrid addresses.
use super::{Address, tracker::OutputTags, *};
use crate::data_api::{HybridPayment, PendingIronwoodSpends};
use crate::pq_shielded::{
    prove::{NoteDelivery, NoteDeliveryContext, OutputRole},
    *,
};
use orchard::bundle::opaque_payloads::OpaquePayload;

/// Encrypts the payment and the change of one transaction.
struct HybridDelivery<'a> {
    key: &'a ViewingKey,
    to: &'a Address,
    change: Address,
    payment_tags: OutputTags,
    change_tags: OutputTags,
    /// Optional per-output recording of `(kem_coins, payload)` for offline hardware signers.
    recorded: Option<Vec<Option<([u8; 32], OpaquePayload)>>>,
}

impl NoteDelivery for HybridDelivery<'_> {
    fn deliver(
        &mut self,
        output: NoteDeliveryContext<'_>,
    ) -> Result<Option<(JoinSplitOutput, OpaquePayload)>, Error> {
        let NoteDeliveryContext {
            note, memo, role, ..
        } = output;
        let (to, tags) = match role {
            OutputRole::Padding => {
                if let Some(rec) = &mut self.recorded {
                    rec.push(None);
                }
                return Ok(None);
            }
            OutputRole::Payment => (self.to, &mut self.payment_tags),
            OutputRole::Change => (&self.change, &mut self.change_tags),
        };
        let (out, payload, coins) = tags
            .encrypt_with_coins(self.key, note, memo, to, &mut rand::rng())
            .map_err(Error::HybridEncryption)?;
        if let Some(rec) = &mut self.recorded {
            rec.push(Some((coins, payload.clone())));
        }
        Ok(Some((out, payload)))
    }
}

/// Proves and stores a payment as [`create`](crate::pq_shielded::create) does, with its payment
/// and its change encrypted under both secrets.
///
/// Pass the history updated by sync. A pending or uncertain counter is retryable.
/// A concurrent send or scan can also require a retry after proving.
/// All inputs, paths, messages and counters come from local storage.
pub fn create<D, A, E>(
    db: &mut D,
    params: &impl Parameters,
    keys: &SpendingKeys,
    proposal: &Proposal<A>,
    ironwood: &TreeState,
    history: &WalletHistory<A>,
) -> Result<TxId, Error<E>>
where
    D: RecoveryTreeRead
        + RecoveryHeadRead
        + crate::data_api::HybridPaymentStore
        + WalletRead<AccountId = A, Error = E>
        + InputSource<AccountId = A, Error = E>,
    A: Copy + Eq + std::hash::Hash,
{
    create_with_before_store(db, params, keys, proposal, ironwood, history, || {})
}

/// Pause after proving to exercise concurrent wallet writes in integration tests.
pub fn create_with_before_store<D, A, E>(
    db: &mut D,
    params: &impl Parameters,
    keys: &SpendingKeys,
    proposal: &Proposal<A>,
    ironwood: &TreeState,
    history: &WalletHistory<A>,
    before_store: impl FnOnce(),
) -> Result<TxId, Error<E>>
where
    D: RecoveryTreeRead
        + RecoveryHeadRead
        + crate::data_api::HybridPaymentStore
        + WalletRead<AccountId = A, Error = E>
        + InputSource<AccountId = A, Error = E>,
    A: Copy + Eq + std::hash::Hash,
{
    let Some(IronwoodRecipient::Hybrid(to)) = proposal.recipient.as_ref() else {
        return Err(Error::Invalid("Expected a hybrid Ironwood payment"));
    };
    let tracker = check_sender(db, proposal.account, history)?;
    let key = tracker.viewing_key();
    if tracker.network().kind != params.network_type() {
        return Err(Error::Invalid("The scanner is for another network"));
    }
    let change = key.receiver_at(0u32, Scope::Internal);
    let viewing = keys.viewing_keys().ok_or(Error::Invalid(WRONG_KEYS))?;
    if &viewing.switched != key.payment_viewing_key() {
        return Err(Error::Invalid(WRONG_KEYS));
    }
    let mut delivery = HybridDelivery {
        key,
        to,
        payment_tags: tracker.sending.tags_for(key, to),
        change_tags: tracker.sending.tags_for(key, &change),
        change,
        recorded: None,
    };
    let unsigned = prepare_inner(
        db,
        params,
        &viewing,
        proposal,
        ironwood,
        None,
        Some(&mut delivery),
    )?;
    let proven = keys
        .approve(&unsigned)
        .and_then(|approval| unsigned.prove(&approval, vec![]))
        .map_err(Error::widen)?;
    before_store();
    // Sync may have advanced the tip or another sender may have used these
    // counters while we proved. Neither may write between this check and storage.
    db.store_hybrid_payment(PaymentToStore { proven, history })
}

struct PaymentToStore<'a, A> {
    proven: Proven<A>,
    history: &'a WalletHistory<A>,
}

impl<A: Copy + Eq + std::hash::Hash, E> HybridPayment<A, E> for PaymentToStore<'_, A> {
    type Error = Error<E>;

    fn wallet_error(error: E) -> Self::Error {
        Error::Wallet(error)
    }

    fn store<D>(self, db: &mut D) -> Result<TxId, Self::Error>
    where
        D: PendingIronwoodSpends
            + WalletWrite
            + WalletRead<AccountId = A, Error = E>
            + InputSource<AccountId = A, Error = E>,
    {
        check_sender(db, self.proven.record.proposal.account, self.history)?;
        self.proven.store(db)
    }
}

fn check_sender<'a, D: PendingIronwoodSpends>(
    db: &D,
    account: D::AccountId,
    history: &'a WalletHistory<D::AccountId>,
) -> Result<&'a AccountTracker, Error<D::Error>> {
    let last = db.get_max_height_hash().map_err(Error::Wallet)?;
    if last.is_none() || history.last_block() != last || !history.sender_ready(account) {
        return Err(Error::SenderHistoryPending);
    }
    let tracker = history
        .tracker(account)
        .ok_or(Error::SenderHistoryPending)?;
    for txid in db
        .get_unmined_ironwood_spends(account)
        .map_err(Error::Wallet)?
    {
        let stored = db.get_transaction(txid).map_err(Error::Wallet)?;
        let can_be_mined = |tx: &Transaction| {
            let expiry = u32::from(tx.expiry_height());
            expiry == 0 || last.is_some_and(|(height, _)| expiry > u32::from(height))
        };
        // Nothing tells when a transaction that is not stored expires, or whether it is hybrid.
        if stored.is_none_or(|tx| can_be_mined(&tx) && tracker.sent(&tx)) {
            return Err(Error::SenderHistoryPending);
        }
    }
    Ok(tracker)
}

/// A prepared hybrid Ironwood payment waiting for an offline hardware signer's Bonsai approval.
///
/// Built using ONLY [`ViewingKeys`] + [`WalletHistory`]: keeps the exact encrypted hybrid outputs,
/// ML-KEM encapsulation coins, and 1,690-byte opaque payloads fixed across `vault_request()` and
/// `read_vault_approval()` so the transaction `sighash` is guaranteed invariant.
pub struct HybridHardwareDraft<A> {
    header: zcash_primitives::transaction::v7::Header,
    recipient_ua: String,
    outputs: Vec<crate::pq_shielded::prove::Output>,
    recorded: Vec<Option<([u8; 32], OpaquePayload)>>,
    unsigned: Unsigned<A>,
}

/// Prepare a hybrid Ironwood payment for an offline hardware signer (e.g. Vizor Vault) using
/// only the account's [`ViewingKeys`] — no spending keys required on the online wallet.
pub fn draft_hardware<D, A, E>(
    db: &D,
    params: &impl Parameters,
    viewing: &ViewingKeys,
    proposal: &Proposal<A>,
    ironwood: &TreeState,
    history: &WalletHistory<A>,
) -> Result<HybridHardwareDraft<A>, Error<E>>
where
    D: RecoveryTreeRead
        + RecoveryHeadRead
        + PendingIronwoodSpends
        + WalletRead<AccountId = A, Error = E>
        + InputSource<AccountId = A, Error = E>,
    A: Copy + Eq + std::hash::Hash,
{
    let Some(IronwoodRecipient::Hybrid(to)) = proposal.recipient.as_ref() else {
        return Err(Error::Invalid("Expected a hybrid Ironwood payment"));
    };
    let tracker = check_sender(db, proposal.account, history)?;
    let key = tracker.viewing_key();
    if tracker.network().kind != params.network_type() {
        return Err(Error::Invalid("The scanner is for another network"));
    }
    if &viewing.switched != key.payment_viewing_key() {
        return Err(Error::Invalid(WRONG_KEYS));
    }
    let change = key.receiver_at(0u32, Scope::Internal);
    let mut delivery = HybridDelivery {
        key,
        to,
        payment_tags: tracker.sending.tags_for(key, to),
        change_tags: tracker.sending.tags_for(key, &change),
        change,
        recorded: Some(Vec::new()),
    };
    let draft =
        crate::pq_shielded::draft_inner(db, params, Some(viewing), proposal, ironwood, None)?;
    let header = draft.header;
    let unsigned = draft
        .build(viewing, Some(&mut delivery))
        .map_err(Error::widen)?;
    let recorded = delivery.recorded.unwrap_or_default();
    if recorded.len() != draft.outputs.len() {
        return Err(Error::Invalid("Hybrid delivery output count mismatch"));
    }
    Ok(HybridHardwareDraft {
        header,
        recipient_ua: to.encode(params.network_type()),
        outputs: draft.outputs,
        recorded,
        unsigned,
    })
}

impl<A: Copy + Eq + std::hash::Hash> HybridHardwareDraft<A> {
    /// The exact v7 transaction `sighash` bound to the prepared hybrid outputs.
    pub fn sighash(&self) -> [u8; 32] {
        self.unsigned.built.effects.sighash()
    }

    /// Encode the experimental `HWKS\x0f\x05` hybrid payment request for Vizor Vault.
    pub fn vault_request(&self) -> Result<Vec<u8>, Error> {
        use crate::pq_shielded::prove::To;

        fn push_prefixed(out: &mut Vec<u8>, data: &[u8]) {
            out.extend((data.len() as u32).to_le_bytes());
            out.extend(data);
        }

        for output in &self.outputs {
            let text = output.memo.as_slice();
            let printable = output.memo == MemoBytes::empty()
                || (!text.is_empty() && text.iter().all(|c| matches!(c, b'\n' | b' '..=b'~')));
            if !printable {
                return Err(Error::Invalid("Hardware signer can't show this memo"));
            }
        }

        let mut out = Vec::with_capacity(8192);
        out.extend_from_slice(b"HWKS\x0f\x05");
        out.extend(self.header.consensus_branch_id.to_le_bytes());
        out.extend(self.header.expiry_height.to_le_bytes());
        out.extend(self.unsigned.record.proposal.terms.fee.to_le_bytes());
        out.push(1u8); // sighash always present
        out.extend(self.sighash());
        push_prefixed(&mut out, self.recipient_ua.as_bytes());
        out.push(self.unsigned.built.joinsplits.len() as u8);

        let mut outputs_iter = self.outputs.iter();
        let mut rec_iter = self.recorded.iter();
        for js in &self.unsigned.built.joinsplits {
            out.extend([js.inputs.len() as u8, js.outputs.len() as u8]);
            for input in &js.inputs {
                out.extend(input.recipient().to_raw_address_bytes());
                out.extend(input.value().inner().to_le_bytes());
                out.extend(input.rho().to_bytes());
                out.extend(input.rseed().as_bytes());
            }
            for ((made, payload_hash), (output, rec)) in js
                .outputs
                .iter()
                .zip(&js.payloads)
                .zip(outputs_iter.by_ref().zip(rec_iter.by_ref()))
            {
                out.extend(output.value.to_le_bytes());
                out.extend(made.rseed().as_bytes());
                push_prefixed(&mut out, output.memo.as_slice());
                match (&output.to, rec) {
                    (To::Change, Some((coins, payload))) => {
                        out.push(0u8);
                        out.extend(coins);
                        out.extend(payload.as_bytes());
                    }
                    (To::Address(..), Some((coins, payload))) => {
                        out.push(1u8);
                        out.extend(coins);
                        out.extend(payload.as_bytes());
                    }
                    (To::Padding(receiver), None) => {
                        out.push(2u8);
                        out.extend(receiver.to_raw_address_bytes());
                        out.extend(payload_hash.as_bytes());
                    }
                    _ => return Err(Error::Invalid("Hybrid output delivery mismatch")),
                }
            }
        }
        Ok(out)
    }

    /// Verify a Vizor Vault `HWKS\x0f\x04` Bonsai Lite payment approval against the exact
    /// fixed `sighash` of this prepared hybrid transaction.
    pub fn read_vault_approval(&self, reply: &[u8]) -> Result<Approval, Error> {
        use bonsai_reference::SIGNATURE_BYTES;
        use orchard::circuit::ironwood_joinsplit::BonsaiAuthorization;
        use orchard::hardware_wallet::{BONSAI_V2, payment_message};

        let body = reply
            .strip_prefix(b"HWKS\x0f\x04")
            .ok_or(Error::Invalid("Not a valid hardware signer reply"))?;
        let sighash = self.sighash();
        let crate::pq_shielded::prove::Witnesses::Payment { fives, two } =
            &self.unsigned.built.witnesses
        else {
            return Err(Error::Invalid("Not a payment transaction"));
        };
        let public_key = self.unsigned.built.keys.public_key;
        let inputs = crate::pq_shielded::prove::payment_inputs(fives.len(), two.is_some());
        let message = payment_message(&sighash, &inputs);
        let rest = body
            .strip_prefix(&public_key)
            .ok_or(Error::Invalid("Hardware signer public key mismatch"))?;
        let (len_bytes, sig_bytes) = rest
            .split_first_chunk::<4>()
            .ok_or(Error::Invalid("Truncated hardware signer reply"))?;
        if u32::from_le_bytes(*len_bytes) as usize != sig_bytes.len() {
            return Err(Error::Invalid("Malformed hardware signer reply length"));
        }
        let signature: [u8; SIGNATURE_BYTES] = sig_bytes
            .try_into()
            .map_err(|_| Error::Invalid("Invalid Bonsai signature length"))?;
        if !bonsai_reference::verify(&public_key, &message, BONSAI_V2.context, &signature) {
            return Err(Error::Invalid("Hardware signer Bonsai signature invalid"));
        }
        Ok(Approval {
            sighash,
            kind: crate::pq_shielded::prove::ApprovalKind::Payment(Box::new(
                BonsaiAuthorization {
                    public_key,
                    inputs,
                    signature,
                },
            )),
        })
    }

    /// Prove the fixed hybrid transaction with the verified Vault [`Approval`] and store it
    /// atomically through [`crate::data_api::HybridPaymentStore`].
    pub fn finish<D, E>(
        self,
        db: &mut D,
        approval: &Approval,
        history: &WalletHistory<A>,
    ) -> Result<TxId, Error<E>>
    where
        D: crate::data_api::HybridPaymentStore
            + WalletRead<AccountId = A, Error = E>
            + InputSource<AccountId = A, Error = E>,
    {
        let proven = self.unsigned.prove(approval, vec![]).map_err(Error::widen)?;
        db.store_hybrid_payment(PaymentToStore { proven, history })
    }
}
