/-
name: APFSeeker_Each_represented_state_has_another_a_quarter_turn_on_with_the_same_weights_of_every_outcome_after_every_represented_run_and_the_fixed_questions_tell_them_apart
title: Each represented state has another a quarter turn on with the same weights of every outcome after every represented run, and the fixed questions tell them apart
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 374 (Closet seeker/374), 23 December 2026, 15:05. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 advance, throughClosed, quarter: the weights are had from the comparison with itself.
note: P11 stays counted.  No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheComparisonOfAStateWithItselfAndTheWeightOfAnOutcome
import Theorems.Thm_APFSeeker_That_one_reader_is_the_ordered_reading_of_the_chain_the_readers_so_had_are_just_the_scores_of_K2_and_after_a_run_they_give_the_weights_of_the_named_outcomes
import Theorems.Thm_APFSeeker_Any_memory_from_which_the_fixed_questions_can_be_answered_tells_apart_all_the_raw_numbers_that_differ_and_what_is_had_against_itself_does_not
import Definitions.Def_APFSeeker_APreparationComparedWithItselfAfterEveryRun

set_option autoImplicit false

noncomputable section

namespace Seeker.Raw374

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370 APFSib.K2OneRun Astra.MergeReread Seeker.Link371 Seeker.Find372

open APFOne (gTwo cap)

open Seeker.Raw373

variable {n : ℕ} (δ : NNReal) (C : ℕ → NNReal) (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g) (hd : 0 < δ)

open APFSib.TheFarEndAtTheEnds

open scoped ComplexConjugate

theorem advance (w : List (RMove n)) {x y : Fin n → ℂ} (h : Rotates x y) :
    Rotates (ract w *ᵥ x) (ract w *ᵥ y) := by
  obtain ⟨u,hu,e⟩ := h
  have r : y = u • x := funext e
  rw [r,mulVec_smul]
  exact ⟨u,hu,fun _ => rfl⟩

include hC hd

theorem throughClosed (j : Rd n) (w : List (RMove n)) (M : OccMs n) (k : Fin M.1)
    (s t : OccSt n) (h : closed s = closed t) : result w M k s = result w M k t := by
  have eq := (orbit _ _).mpr (advance w ((orbit s.1 t.1).mp h))
  have weight (a : OccSt n) :
      evaluate (ract w *ᵥ a.1) (ract w *ᵥ a.1) (M.2.1 k).1 = result w M k a :=
    (outcome δ C hC hd j a w M k).2 _ ((Raw373.only δ C hC hd j _ _ _).mpr rfl)
  rw [← weight s,← weight t,eq]

theorem quarter (j : Rd n) (s : OccSt n) :
    ∃ t : OccSt n, t.1 = Complex.I • s.1 ∧ closed s = closed t ∧
      panelRead j s.1 ≠ panelRead j t.1 ∧
      ∀ w M k, result w M k s = result w M k t := by
  let y := Complex.I • s.1
  have eq : evaluate s.1 s.1 = evaluate y y :=
    (orbit _ _).mpr ⟨Complex.I,by simp,fun _ => rfl⟩
  have hs : evaluate s.1 s.1 1 = 1 := by
    rw [compareReader δ C hd j hC]
    exact s.2
  have hy : state y 1 = 1 := by
    change twoEnded y y 1 = 1
    rw [← compareReader δ C hd j hC,← eq,hs]
  have nz : s.1 ≠ 0 := by
    intro zero
    rw [zero,expand] at hs
    simp at hs
  refine ⟨⟨y,hy⟩,rfl,eq,?_,fun w M k => throughClosed δ C hC hd j w M k _ _ eq⟩
  intro same
  have bad : (1:ℂ) = Complex.I := fixed j s.1 nz (by simpa only [one_smul] using same)
  have err := congrArg Complex.re bad
  norm_num at err

end Seeker.Raw374
