/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_TheShareAScoreOnTheEightRealPartsGivesAnEffectOfTheJointOnAMixtureWithMeetingsReadAndWithMeetingsHeldOrRead
title: The share a score on the eight real parts gives an effect of the joint on a mixture, with meetings read
 and with meetings held or read
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 20:16 Pacific: "Proceed", on this seat's line before it: "Next I try to type the
 fourth piece". Row 267's definitions of the share a table gives (APFSib.ScoreShare: parts8, scoreShare,
 scoreShareH), which these follow with a score in the table's place.
status: SUPPLIED definitions. A score here is any real number given to eight real parts. No table is named.
statement: in words.
 1. (shareOf) With meetings read. For each joint of the mixture: the score of what each yes-leaf of the effect
    leaves of that joint, added over the leaves, divided by the score of the joint. Then these are added over
    the mixture with its weights. It is row 267's scoreShare with the score in place of the table's own sum.
 2. (shareOfH) The same with meetings held or read.
note: Nothing here says a score or a share is a probability. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFSib_AScoreCarriedFromAJointToFourComplexNumbersByItsTableOnTheirEightRealPartsAndTheShareItGivesAnEffectOfTheJointOnAMixture

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.JointBridge APFSib.HoldWorld APFSib.JointFragH
  APFSib.ScoreShare

namespace APFSib.SpanShare

variable {S : Type} {A : S → Type}

/-- 1. The share a score on the eight real parts gives an effect of the joint on a mixture of joints, with
meetings read. -/
noncomputable def shareOf (Q : (Fin 8 → ℝ) → ℝ) {sem : ∀ s, A s → Inst S} {meets : S → S → Bool}
    {s0 : Fin 4 → S} (σ : JMix)
    (x : Σ t : TreeM (JAct4 A meets) (jsem4 sem meets) s0, (Fin (leafNM t) → Bool)) : ℝ :=
  ∑ i, ((σ.2.1 i).1 : ℝ) *
    ((∑ q : Fin (leafNM x.1) × (Fin 2 × Fin 2), if x.2 q.1 then
        Q (parts8 (carrierK4 x.1 q *ᵥ APFSib.Place.toC (σ.2.1 i).2)) else 0) /
      Q (APFSib.Score.coords8 (σ.2.1 i).2))

/-- 2. The same with meetings held or read. -/
noncomputable def shareOfH (Q : (Fin 8 → ℝ) → ℝ) {sem : ∀ s, A s → Inst S} {meets : S → S → Bool}
    {s0 : Fin 4 → S} (σ : JMix)
    (x : Σ t : TreeM (JAct4H A meets) (jsem4H sem meets) s0, (Fin (leafNM t) → Bool)) : ℝ :=
  ∑ i, ((σ.2.1 i).1 : ℝ) *
    ((∑ q : Fin (leafNM x.1) × (Fin 2 × Fin 2), if x.2 q.1 then
        Q (parts8 (carrierK4H x.1 q *ᵥ APFSib.Place.toC (σ.2.1 i).2)) else 0) /
      Q (APFSib.Score.coords8 (σ.2.1 i).2))

end APFSib.SpanShare
