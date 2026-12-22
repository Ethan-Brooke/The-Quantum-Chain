/-
name: APFSib_TwoMembersOfOneContextAPairAsOneReadingAndEachMembersStepsRunsAndReadoutsDoneAtEveryRingOfTheOther
title: Two members of one context, a pair as one reading, and each member's steps, runs and readouts done at every ring of the other
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K4 on the rebuilt occupant, Closet 6467fb5fa, 22 December 2026, on the author's word to him of 12:08, "We got k3. Let's roll on k4!";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. ringAt: ring (i, j). across: what the first holds, carried across the second.
 2. firsts, seconds, everyRing: a hold of one member done at every ring of the other; and one knock of every ring.
 3. firstMove, secondMove, firstRun, secondRun: the same of moves and runs.
 4. inFirst, inSecond: each member's readouts among the context's.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AQuestionsOwnReferenceWhatIsPaidAndReturnedAgainstItAndItsEffect
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_with_each_question_carrying_its_own_fixed_reference_so_what_is_returned_is_of_the_merged_classes

set_option autoImplicit false

namespace APFSib.K4OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose

open scoped Kronecker

variable {m n : ℕ}

/-- Ring `(i, j)` of the context: the first member's ring `i` at the second member's ring `j`. -/
abbrev ringAt : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv

/-- **What the first member holds, carried across the second.** At the second's ring `j`, the first's reading, knocked as
many times as the second's ring `j` stands knocked. -/
def across (a : Outs m) (b : Outs n) : Outs (m * n) := fun p =>
  xor (a ((ringAt.symm p.1).1, xor p.2 (xor (b ((ringAt.symm p.1).2, false)) (b ((ringAt.symm p.1).2, true)))))
    (xor (b ((ringAt.symm p.1).2, false)) (p.2 && xor (b ((ringAt.symm p.1).2, false)) (b ((ringAt.symm p.1).2, true))))

/-- A hold of the first member, done at every ring of the second. -/
def firsts (n : ℕ) (h : Hold m) : Hold (m * n) :=
  ⟨(ringAt.symm.trans (Equiv.prodCongr h.σ (Equiv.refl (Fin n)))).trans ringAt,
    fun r => h.b (ringAt.symm r).1, fun r => h.c (ringAt.symm r).1⟩

/-- A hold of the second member, done at every ring of the first. -/
def seconds (m : ℕ) (h : Hold n) : Hold (m * n) :=
  ⟨(ringAt.symm.trans (Equiv.prodCongr (Equiv.refl (Fin m)) h.σ)).trans ringAt,
    fun r => h.b (ringAt.symm r).2, fun r => h.c (ringAt.symm r).2⟩

/-- One knock of every ring read. -/
def everyRing (n : ℕ) : Hold n := ⟨1, fun _ => true, fun _ => true⟩

/-- One move of the first member, done at every ring of the second. -/
def firstMove (n : ℕ) : RMove m → List (RMove (m * n))
  | .knock k => (List.finRange n).map fun j => RMove.knock (ringAt (k, j))
  | .exch σ => [RMove.exch ((ringAt.symm.trans (Equiv.prodCongr σ (Equiv.refl (Fin n)))).trans ringAt)]

/-- One move of the second member, done at every ring of the first. -/
def secondMove (m : ℕ) : RMove n → List (RMove (m * n))
  | .knock k => (List.finRange m).map fun i => RMove.knock (ringAt (i, k))
  | .exch σ => [RMove.exch ((ringAt.symm.trans (Equiv.prodCongr (Equiv.refl (Fin m)) σ)).trans ringAt)]

def firstRun (n : ℕ) (w : List (RMove m)) : List (RMove (m * n)) := w.flatMap (firstMove n)

def secondRun (m : ℕ) (w : List (RMove n)) : List (RMove (m * n)) := w.flatMap (secondMove m)

/-- **The first member's readouts among the context's.** -/
noncomputable def inFirst (n : ℕ) : Matrix (Fin m) (Fin m) ℂ →⋆ₐ[ℂ] Matrix (Fin (m * n)) (Fin (m * n)) ℂ where
  toFun X := (X ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)).submatrix ringAt.symm ringAt.symm
  map_one' := by simp
  map_mul' X Y := by rw [submatrix_mul_equiv, ← mul_kronecker_mul, one_mul]
  map_zero' := by simp
  map_add' X Y := by rw [add_kronecker]; rfl
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_kronecker, one_kronecker_one, submatrix_smul]; simp
  map_star' X := by
    rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]

/-- **The second member's readouts among the context's.** -/
noncomputable def inSecond (m : ℕ) : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] Matrix (Fin (m * n)) (Fin (m * n)) ℂ where
  toFun X := ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ X).submatrix ringAt.symm ringAt.symm
  map_one' := by simp
  map_mul' X Y := by rw [submatrix_mul_equiv, ← mul_kronecker_mul, one_mul]
  map_zero' := by simp
  map_add' X Y := by rw [kronecker_add]; rfl
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, kronecker_smul, one_kronecker_one, submatrix_smul]; simp
  map_star' X := by
    rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]

end APFSib.K4OnTheOccupant
