/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFTarget_KProcessReadAsTheUnitaryClosureAndTheFarEndAsRuled
title: KProcess read as the unitary closure, as the author ruled, and the far end as ruled: items (i) to (iv) and (vi), the closure reading of saturation, and the unitary closure reading of process saturation
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 16:22 Pacific: "KProcess is read as the unitary closure: every
 unitary is approached by the action of a returning list." Row 104's KProcess and Processes; row 107's Near and
 KSaturationClosure; row 114, where KProcess as typed fails for the bridge's representation.
status: SUPPLIED. Names for the target only. Nothing here is a world, and nothing here is derived. "Approached by the
 action" is typed as: for every positive ε some process acts on every state's matrix nearer than ε, entry by entry, to
 the unitary's action on it. This reading of the ruling's words is this seat's.
statement: in words.
 1. KProcessUnitary R P: for every unitary Q on the carrier and every ε above nought, some process p acts on every
    state s so that the matrix of what p makes of s is nearer than ε, entry by entry, to Q times the matrix of s times
    Q's adjoint.
 2. StrongTargetAsRuled F P: some representation of F meets items (i) to (iv) and (vi), the closure reading of
    saturation, and KProcessUnitary.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFTarget_TwoReadingsOfSaturationTheClosureReadingAndTheGaussianRationalReadingAndTheStrongTargetHeldToTheClosureReading

set_option autoImplicit false

namespace APFTarget

/-- 1. Further K, process saturation read as the unitary closure. -/
def KProcessUnitary {F : Fragment} (R : SoundRep F) (P : Processes F) : Prop :=
  ∀ Q : Matrix (Fin R.n) (Fin R.n) ℂ, ct Q * Q = 1 → ∀ ε : ℝ, 0 < ε →
    ∃ p : P.Pr, ∀ s, Near ε (R.ρ (P.act p s)) (Q * R.ρ s * ct Q)

/-- 2. The far end as ruled. -/
def StrongTargetAsRuled (F : Fragment) (P : Processes F) : Prop :=
  ∃ R : SoundRep F, ProcessRep R P ∧ KSaturationClosure R ∧ KProcessUnitary R P

end APFTarget
