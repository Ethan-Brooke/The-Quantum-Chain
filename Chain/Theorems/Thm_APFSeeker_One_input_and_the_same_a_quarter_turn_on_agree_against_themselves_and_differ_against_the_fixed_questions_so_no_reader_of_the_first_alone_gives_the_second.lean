/-
name: APFSeeker_One_input_and_the_same_a_quarter_turn_on_agree_against_themselves_and_differ_against_the_fixed_questions_so_no_reader_of_the_first_alone_gives_the_second
title: One input and the same a quarter turn on agree against themselves and differ against the fixed questions, so no reader of the first alone gives the second
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 374 (Closet seeker/374), 23 December 2026, 15:05. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 turn, noRecordReader: already with one entry.
note: P11 stays counted.  No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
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

open scoped ComplexConjugate

include hC hd in
theorem turn (j : Rd n) :
    ∃ p q : RawBatch n, readList p = ([high n],⟨1,by decide⟩) ∧
      readList q = ([cknock (high n)],⟨1,by decide⟩) ∧
      number δ C j q = Complex.I • number δ C j p ∧
      self δ j p = self δ j q ∧ askPanel δ j p ≠ askPanel δ j q := by
  obtain ⟨p,hp⟩ := onto (([high n],⟨1,by decide⟩) : Batch n)
  obtain ⟨q,hq⟩ := onto (([cknock (high n)],⟨1,by decide⟩) : Batch n)
  have first : number δ C j p = phases (high n) := by
    rw [number,hp,at_price ofMarks δ C hC hd]
    change ((1:ℕ):ℝ)⁻¹ • famNum [high n] = _
    simp [famNum]
  have second : number δ C j q = phases (cknock (high n)) := by
    rw [number,hq,at_price ofMarks δ C hC hd]
    change ((1:ℕ):ℝ)⁻¹ • famNum [cknock (high n)] = _
    simp [famNum]
  have rot : number δ C j q = Complex.I • number δ C j p := by
    rw [first,second]
    funext i
    change -Complex.I = Complex.I * (-1)
    rw [mul_neg_one]
  refine ⟨p,q,hp,hq,rot,(records δ C hC hd j p q).mpr
    ⟨Complex.I,by simp,fun i => congrFun rot i⟩,?_⟩
  intro e
  have d := (identify δ C hC hd j p q).mp e
  rw [first,second] at d
  have impossible := congrFun d j.1
  change (-1:ℂ) = -Complex.I at impossible
  have h := congrArg Complex.re impossible
  norm_num at h

include hd hC in
theorem noRecordReader (j : Rd n) :
    ¬ ∃ f : (List (RMove n) → ℝ) → Rd n → ℝ, ∀ p, f (self δ j p) = askPanel δ j p := by
  rintro ⟨f,h⟩
  obtain ⟨p,q,_,_,_,e,d⟩ := turn δ C hC hd j
  exact d ((h p).symm.trans ((congrArg f e).trans (h q)))

end Seeker.Raw374
