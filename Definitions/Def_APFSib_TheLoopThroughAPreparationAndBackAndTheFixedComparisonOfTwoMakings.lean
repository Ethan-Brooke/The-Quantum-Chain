/-
name: APFSib_TheLoopThroughAPreparationAndBackAndTheFixedComparisonOfTwoMakings
title: The loop through a preparation and back, and the fixed comparison of two makings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet 5f45e4a27, 22 December 2026, on the author's word to her of 10:03, "Yes", to working on K2's main weak spot, and on Auditor 281;
 research, not reviewed by the Auditor, carried under record 196.
status: definitions only.
statement: in words.
 1. loop: prepare through b, do w, and go back through b.
 2. both, wide: two readings held on twice the rings, and a hold done to the first of them.
 3. compareAt, markedAt, compareWord, compared: the comparison of two makings at one ring, what it draws, its word, and what it pays.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheEffectOfARunWhatIsReturnedTheStateOfAFamilyOfPreparationsAndItsDensity
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_the_certain_effect_what_is_returned_the_order_from_families_of_preparations_and_each_states_one_density

set_option autoImplicit false

namespace APFSib.K2FixedClose

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant

variable {n : ℕ}

/-- A closed loop from the seat: prepare through `b`, do the run `w`, and go back through `b`. -/
def loop (b w : List (RMove n)) : List (Hold n) := holdsOf b ++ (holdsOf w ++ holdsOf (rwalkBack b))

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

/-- Two readings held together in one context: the first on the first `n` rings, the second on the next. -/
def both (p q : Outs n) : Outs (n + n) := fun x => Fin.addCases (motive := fun _ => Bool) (fun i => p (i, x.2)) (fun i => q (i, x.2)) x.1

/-- A hold of the first `n` rings; the next are left alone. -/
def wide (h : Hold n) : Hold (n + n) :=
  ⟨finSumFinEquiv.symm.trans ((Equiv.sumCongr h.σ (Equiv.refl (Fin n))).trans finSumFinEquiv),
    Fin.addCases (motive := fun _ => Bool) h.b fun _ => false, Fin.addCases (motive := fun _ => Bool) h.c fun _ => false⟩

/-- **The fixed comparison at ring `r`:** ring `r` of the second making changes places with the reference, and ring `r` of
the first is turned right round. Then ring `r` of the first is read against ring `r` of the second. -/
def compareAt (r : Fin n) : Hold (n + n + 1) :=
  ⟨Equiv.swap 0 (Fin.natAdd n r).succ, fun _ => false, fun s => decide (s = (Fin.castAdd n r).succ)⟩

/-- What reads marked on ring `r` once the comparison is made, on readings `a` and `b`. -/
def markedAt (r : Fin n) (a b : Outs n) : Finset (Rd (n + n)) :=
  (marked (readAgainst ((compareAt r).act (place (both a b))))).filter fun i => i.1 = Fin.castAdd n r

/-- The word of the comparison at ring `r`: the run on the first making, the comparison, and the drawing of `S`. -/
noncomputable def compareWord (w : List (RMove n)) (r : Fin n) (S : Finset (Rd (n + n))) : Word Fr (n + n) (n + n) :=
  after ((holdsOf w).map wide) (Word.cons (Fr.hold (compareAt r)) (drawAll S.toList))

/-- What the comparisons of two makings pay, less `n e`. -/
noncomputable def compared (e : NNReal) (w : List (RMove n)) (q p : Outs n) : ℝ :=
  ∑ r : Fin n, (calibration e (n + n) (resource (n + n) ⟨n + n, compareWord w r (markedAt r (doneTo (holdsOf w) p) q)⟩) : ℝ) - e * n

end APFSib.K2FixedClose
