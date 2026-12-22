/-
name: APFSib_TwoMembersThatCommuteAndGenerateAContextTheSecondMemberReadTheOtherWayRoundAndTheTwoChangedOver
title: Two members that commute and generate a context, the second member read the other way round, and the two changed over
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K4 on the rebuilt occupant, Closet 6467fb5fa, 22 December 2026, on the author's word to him of 12:08, "We got k3. Let's roll on k4!";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. Together: clauses 25, 26 and 28, with nothing said of the turn. overC: a real map that keeps the quarter turn, as a complex one.
 2. inMirror, knockedBack: the second member's readouts conjugated, and its run with each knock done as a knock back.
 3. changeOver: ring (i, j) takes ring (j, i).
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.RingTheory.SimpleRing.Matrix
import Definitions.Def_APFSib_FormalSumsOfAMembersRunsDoneOnTheContextOneMembersRunsAfterTheOthersAndFamiliesTakenPairByPair
import Theorems.Thm_APFSib_the_two_members_readouts_commute_share_one_quarter_turn_and_generate_every_readout_and_the_composite_is_the_whole_complex_tensor_product

set_option autoImplicit false

namespace APFSib.K4OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose

open scoped Kronecker TensorProduct

variable {m n N : ℕ}

/-- Two members' readouts in a context of `N` rings, as clauses 25, 26 and 28 ask, with nothing said of the turn. -/
structure Together (jA : Matrix (Fin m) (Fin m) ℂ →ₐ[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (jB : Matrix (Fin n) (Fin n) ℂ →ₐ[ℝ] Matrix (Fin N) (Fin N) ℂ) : Prop where
  commute : ∀ X Y, Commute (jA X) (jB Y)
  generate : Algebra.adjoin ℝ (Set.range jA ∪ Set.range jB) = ⊤

/-- A real algebra map that keeps the quarter turn is complex. -/
noncomputable def overC (j : Matrix (Fin m) (Fin m) ℂ →ₐ[ℝ] Matrix (Fin N) (Fin N) ℂ) (hj : j (Complex.I • 1) = Complex.I • 1) :
    Matrix (Fin m) (Fin m) ℂ →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
  { j.toRingHom with
    commutes' := fun c => by
      show j (algebraMap ℂ _ c) = algebraMap ℂ _ c
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      have e : ∀ {k : ℕ}, c • (1 : Matrix (Fin k) (Fin k) ℂ) = c.re • 1 + c.im • (Complex.I • 1) := fun {k} => by
        conv_lhs => rw [← Complex.re_add_im c]
        rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
      rw [e, map_add, map_smul, map_smul, hj, map_one, ← e] }

/-- The second member read the other way round: its readouts with every entry conjugated. -/
noncomputable def inMirror (m : ℕ) : Matrix (Fin n) (Fin n) ℂ →ₐ[ℝ] Matrix (Fin (m * n)) (Fin (m * n)) ℂ :=
  ((inSecond m).toAlgHom.restrictScalars ℝ).comp (Complex.conjAe.toAlgHom.mapMatrix)

/-- The second member's run with each knock done three times, which is a knock back. -/
def knockedBack (w : List (RMove n)) : List (RMove n) :=
  w.flatMap fun k => match k with
    | .knock k => [.knock k, .knock k, .knock k]
    | .exch σ => [.exch σ]

/-- Change the two members over: ring `(i, j)` takes ring `(j, i)`. It is one exchange of the context's rings. -/
def changeOver (n : ℕ) : Hold (n * n) := ⟨(ringAt.symm.trans (Equiv.prodComm (Fin n) (Fin n))).trans ringAt, fun _ => false, fun _ => false⟩

end APFSib.K4OnTheOccupant
