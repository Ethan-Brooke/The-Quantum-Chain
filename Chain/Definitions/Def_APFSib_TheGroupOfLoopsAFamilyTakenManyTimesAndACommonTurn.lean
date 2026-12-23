/-
name: APFSib_TheGroupOfLoopsAFamilyTakenManyTimesAndACommonTurn
title: The group of loops, a family taken many times, and a common turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K3 on the rebuilt occupant, Closet 20b1b7c8e, 22 December 2026, on the author's word to him of 10:54, "K2 is discharged. Let's roll on
 k3!"; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. loopGroup: the turns that loops make, as a group of size-keeping matrices, with walking back for the inverse.
 2. copies: a family side by side with itself, k times.
 3. CommonTurn: a number that some loop multiplies every ring's number by.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Definitions.Def_APFSib_AFamilyWalkedBackOneFamilyAfterAnotherALoopAgainstItsReferenceAndTheTurnItMakes
import Theorems.Thm_APFSib_a_loop_is_a_family_that_its_walk_back_undoes_to_every_completed_score_and_loops_done_one_after_another_or_walked_back_are_loops

set_option autoImplicit false

namespace APFSib.K3OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

/-- **1. The loops are a group,** in the unitary matrices of the rings: one after another for product, doing nothing for
the unit, and walking back for the inverse. -/
noncomputable def loopGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n) ℂ) where
  carrier := {Un | ∃ L S, LoopNum L S ∧ (Un : Matrix (Fin n) (Fin n) ℂ) = turnOf L S}
  one_mem' := ⟨1, [[]], loop_nothing, by simp [turnOf, runNum, ract]⟩
  mul_mem' := by
    rintro Un Un' ⟨L, S, h, e⟩ ⟨L', S', h', e'⟩
    refine ⟨L * L', then_ S' S, loop_then L' L S' S h' h, ?_⟩
    show (Un : Matrix (Fin n) (Fin n) ℂ) * (Un' : Matrix (Fin n) (Fin n) ℂ) = _
    rw [e, e', turnOf, turnOf, turnOf, then_num, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    push_cast; rw [mul_inv]
  inv_mem' := by
    rintro Un ⟨L, S, h, e⟩
    refine ⟨L, back S, loop_back L S h, ?_⟩
    show star (Un : Matrix (Fin n) (Fin n) ℂ) = _
    rw [e, star_eq_conjTranspose, turnOf, turnOf, back, runNum_back, conjTranspose_smul, star_trivial]

/-- `k` copies of a family, side by side. -/
def copies (k : ℕ) (S : List (List (RMove n))) : List (List (RMove n)) := (List.replicate k S).flatten

/-- A common turn: a number that some loop multiplies every ring's number by. -/
def CommonTurn (n : ℕ) (z : ℂ) : Prop := ∃ L S, LoopNum (n := n) L S ∧ turnOf L S = z • (1 : Matrix (Fin n) (Fin n) ℂ)

end APFSib.K3OnTheOccupant
