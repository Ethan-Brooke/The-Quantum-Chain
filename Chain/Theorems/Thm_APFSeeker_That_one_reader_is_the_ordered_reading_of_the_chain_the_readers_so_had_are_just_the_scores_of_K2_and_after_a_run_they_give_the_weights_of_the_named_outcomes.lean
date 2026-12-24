/-
name: APFSeeker_That_one_reader_is_the_ordered_reading_of_the_chain_the_readers_so_had_are_just_the_scores_of_K2_and_after_a_run_they_give_the_weights_of_the_named_outcomes
title: That one reader is the ordered reading of the chain, the readers so had are just the scores of K2, and after a run they give the weights of the named outcomes
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 373 (Closet seeker/373), 23 December 2026, 14:33. The part that quotes the tree is left out and the module quoted is used in its place. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 compareReader, scoreSet, outcome: the chain enters only here.
note: P11 stays counted. It is on the represented fragment, with the ends as they are named there. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_Among_readers_that_are_real_linear_in_the_matrix_the_paid_comparisons_on_raw_marks_leave_just_one_also_at_unequal_ends
import Definitions.Def_APFSeeker_TheReaderBuiltFromTheSignedEntriesAndAReaderThatFitsTheMarks
import Definitions.Def_APFSib_TheOccupantsRunsAsTheProcessesOfItsFragmentOnNRingsAndTheDensityOfANumber

set_option autoImplicit false

noncomputable section

namespace Seeker.Raw373

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370 APFSib.K2OneRun Astra.MergeReread Seeker.Link371 Seeker.Find372

open APFOne (gTwo cap)

variable {n : ℕ} (δ : NNReal) (C : ℕ → NNReal) (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g)

open APFSib.TheFarEndAtTheEnds

/-- The only chain-dependent part starts here. The reader has already been
    fixed on all matrices by the raw marks calculation and real linearity. -/
theorem compareReader (hd : 0 < δ) (j : Rd n) (hfull : ∀ g, δ * (2 * g : ℕ) ≤ C g) :
    ∀ x y : Fin n → ℂ, evaluate x y = twoEnded x y := by
  apply (assignment ofMarks δ C hfull hd j evaluate).mp
  intro w x y
  have r := (only δ C hfull hd j x y (evaluate x y)).mpr rfl w
  rw [fits,sameSamples δ C hfull ofMarks] at r
  exact r

include hC in
theorem scoreSet (hd : 0 < δ) (j : Rd n) :
    {A | ∃ x y, calibrated δ C j x y A} = APFSib.K2Readout.scores n := by
  ext A
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨(x,y),((only δ C hC hd j x y A).mp h |>.trans (compareReader δ C hd j hC x y)).symm⟩
  · rintro ⟨⟨x,y⟩,rfl⟩
    exact ⟨x,y,(only δ C hC hd j x y _).mpr (compareReader δ C hd j hC x y).symm⟩

include hC in
theorem outcome (hd : 0 < δ) (j : Rd n) (s : OccSt n) (w : List (RMove n))
    (M : OccMs n) (i : Fin M.1) :
    let x := ract w *ᵥ s.1
    (∃! A, calibrated δ C j x x A) ∧
    ∀ A, calibrated δ C j x x A →
      A (M.2.1 i).1 =
        (occupantFragment n).weight ((occupantProcesses n).act w s)
          ((occupantFragment n).effectOf M i) := by
  intro x
  refine ⟨⟨evaluate x x,(only δ C hC hd j x x _).mpr rfl,
    fun A h => (only δ C hC hd j x x A).mp h⟩,?_⟩
  intro A h
  rw [(only δ C hC hd j x x A).mp h, compareReader δ C hd j hC x x]
  rfl

end Seeker.Raw373
