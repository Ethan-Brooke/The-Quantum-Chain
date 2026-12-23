/-
name: APFSib_a_loop_is_a_family_that_its_walk_back_undoes_to_every_completed_score_and_loops_done_one_after_another_or_walked_back_are_loops
title: A loop is a family that its walk back undoes to every completed score, and loops done one after another, or walked back, are loops
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K3 on the rebuilt occupant, Closet 20b1b7c8e, 22 December 2026, on the author's word to him of 10:54, "K2 is discharged. Let's roll on
 k3!"; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 A family is a list of closed runs with no record of which was which (record 252), and its number is the sum of theirs.
 1. loop_iff: a family undone by its walk back, either way about, to every completed score, against L times L runs that do nothing, is one whose
    number keeps size, times L.
 2. turnOf_unitary: what a loop does, with its reference taken out, keeps size.
 3. loop_nothing, loop_then, loop_back: doing nothing, one loop after another, and a loop walked back are loops.
note: The first of two parts of Sib's LoopsAndTheCircle. Cut there because the group of loops, a definition, uses these theorems. The bound name of a matrix is written Un, as the gate asks. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AFamilyWalkedBackOneFamilyAfterAnotherALoopAgainstItsReferenceAndTheTurnItMakes
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_every_merged_score_is_one_run_with_one_bill_when_the_members_are_held_side_by_side_on_rings_of_their_own
import Definitions.Def_APFSib_ManyReadingsHeldSideBySideOnRingsOfTheirOwnAndTheOneRunThatDoesThemAll

set_option autoImplicit false

namespace APFSib.K3OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

theorem then_num (S S' : List (List (RMove n))) : runNum (then_ S S') = runNum S' * runNum S := by
  rw [then_, runNum_through, show runNum [([] : List (RMove n))] = 1 by simp [runNum, ract], Matrix.mul_one]

theorem loop_iff (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (L : ℕ)
    (S : List (List (RMove n))) : IsLoop eps T L S ↔ LoopNum L S := by
  have k := fun A B => (strongly_equivalent_exactly_when_scored_alike eps heps T hT A B).2
  have r : runNum (reference n (L * L)) = ((L : ℝ) * L) • (1 : Matrix (Fin n) (Fin n) ℂ) := by rw [reference_num]; push_cast; rfl
  unfold IsLoop LoopNum
  rw [k, k, then_num, then_num, r, back, runNum_back]
  refine and_congr_right fun hL => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have l0 : ((L : ℝ) * L) ≠ 0 := by have : (0 : ℝ) < L := by exact_mod_cast hL
                                    positivity
  have a : ((((L : ℝ) * L)⁻¹) • (runNum S)ᴴ) * runNum S = 1 := by rw [Matrix.smul_mul, h, smul_smul, inv_mul_cancel₀ l0, one_smul]
  have b := mul_eq_one_comm.1 a
  rw [Matrix.mul_smul] at b
  calc runNum S * (runNum S)ᴴ = ((L : ℝ) * L) • (((L : ℝ) * L)⁻¹ • (runNum S * (runNum S)ᴴ)) := by
        rw [smul_smul, mul_inv_cancel₀ l0, one_smul]
    _ = _ := by rw [b]

theorem turnOf_unitary (L : ℕ) (S : List (List (RMove n))) (h : LoopNum L S) : (turnOf L S)ᴴ * turnOf L S = 1 := by
  have l0 : (L : ℝ) ≠ 0 := by have : (0 : ℝ) < L := by exact_mod_cast h.1
                              exact this.ne'
  rw [turnOf, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h.2, smul_smul,
    show (L : ℝ)⁻¹ * (L : ℝ)⁻¹ * ((L : ℝ) * L) = 1 by field_simp, one_smul]

theorem loop_nothing : LoopNum 1 [([] : List (RMove n))] := by
  refine ⟨le_rfl, ?_⟩
  rw [show runNum [([] : List (RMove n))] = 1 by simp [runNum, ract]]; simp

theorem loop_then (L L' : ℕ) (S S' : List (List (RMove n))) (h : LoopNum L S) (h' : LoopNum L' S') : LoopNum (L' * L) (then_ S S') := by
  refine ⟨Nat.mul_pos h'.1 h.1, ?_⟩
  rw [then_num, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (runNum S')ᴴ, h'.2, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, h.2, smul_smul]
  push_cast; congr 1; ring

theorem loop_back (L : ℕ) (S : List (List (RMove n))) (h : LoopNum L S) : LoopNum L (back S) := by
  have l0 : ((L : ℝ) * L) ≠ 0 := by have : (0 : ℝ) < L := by exact_mod_cast h.1
                                    positivity
  refine ⟨h.1, ?_⟩
  have a : ((((L : ℝ) * L)⁻¹) • (runNum S)ᴴ) * runNum S = 1 := by rw [Matrix.smul_mul, h.2, smul_smul, inv_mul_cancel₀ l0, one_smul]
  have b := mul_eq_one_comm.1 a
  rw [Matrix.mul_smul] at b
  rw [back, runNum_back, conjTranspose_conjTranspose]
  calc runNum S * (runNum S)ᴴ = ((L : ℝ) * L) • (((L : ℝ) * L)⁻¹ • (runNum S * (runNum S)ᴴ)) := by
        rw [smul_smul, mul_inv_cancel₀ l0, one_smul]
    _ = _ := by rw [b]

end APFSib.K3OnTheOccupant
