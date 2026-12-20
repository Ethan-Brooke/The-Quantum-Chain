/-
APF Foundation Ledger — definitions node (session EthanBrooke-01WrrBvu, the builder, 2026-12-20; research, record 196)
name: APFBuilder_TheExchangedStoreAndTheReceiversReferenceNumber
title: The exchanged store and the receiver's reference number
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-20 11:39 Pacific: "Follow up on the auditors lead on10". Auditor 226 (the
 one-pair identity for P10) and Auditor 228 (the two-entry test at a = 1 + i). Seeker 311 (the ordinary store z w and
 the exchanged store i z conj(w), row 3567). Sib's P10 definitions (row 3564).
status: definitions only.
statement: Supplied definitions. 1. exchangedStore: the joint read as i times the first number times the conjugate of
 the second, Seeker 311's other store. 2. refNum: the receiver's reference number 1 + i.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheSharedTurnOnAJointTheProductAndTheConjugatePairingsAndTheTwoSheets

set_option autoImplicit false

namespace APFBuilder.OneLivePair

open APFSib.Commutant APFSib.SharedTurn

/-- 1. Seeker 311's exchanged store: i times the first number times the conjugate of the second. -/
def exchangedStore : GaussianInt →+ GaussianInt →+ GaussianInt where
  toFun z := (AddMonoidHom.mulLeft (turnI * z)).comp mirrorMap
  map_zero' := by ext w <;> simp
  map_add' a b := by ext w <;> simp [mul_add, add_mul]

/-- 2. The receiver's reference number, 1 + i. -/
def refNum : GaussianInt := ⟨1, 1⟩

end APFBuilder.OneLivePair
