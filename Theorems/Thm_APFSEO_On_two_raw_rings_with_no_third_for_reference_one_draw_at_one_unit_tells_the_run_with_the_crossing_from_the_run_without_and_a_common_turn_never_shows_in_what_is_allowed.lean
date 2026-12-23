/-
name: APFSEO_On_two_raw_rings_with_no_third_for_reference_one_draw_at_one_unit_tells_the_run_with_the_crossing_from_the_run_without_and_a_common_turn_never_shows_in_what_is_allowed
title: On two raw rings with no third for reference, one draw at one unit tells the run with the crossing from the run without, and a common turn never shows in what is allowed
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "A reference carried by the raw form" (Closet apf-seo/mobius-raw-rotation-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. fixed_price, run_offer, exists_offer, admits_iff: one named relative mark, one unit, and the record is of it alone.
 2. independent_of_common_rotation: any number of common turns.
 3. route, separate: the two runs allow opposite marks.
note: An offer refused gives no record of a no. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_OneDrawOfANamedRelativeMarkAndTheStagesOfTwoRuns
import Theorems.Thm_APFSEO_A_common_quarter_turn_of_two_raw_rings_leaves_their_relative_phase_as_it_is_whatever_holds_follow_and_the_two_channels_are_fixed_by_that_phase_up_to_the_first_rings_own
import Definitions.Def_APFSEO_TwoRawRingsAndThePhaseOfOneAgainstTheOther

set_option autoImplicit false

namespace RawRotation

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open RingExperiment MobiusStudy TwoRingStudy Complex

theorem fixed_price (eps : NNReal) (l : List (Hold 2)) (b : Bool) :
    calibration eps 1 (resource 1 ⟨1,offer l b⟩) = eps := by
  have d : drawn (offer l b) = {(0,b)} := by
    induction l with
    | nil => rfl
    | cons h l ih => exact ih
  rw [bill,d]
  simp

/-- The whole word executes from a clean launch exactly on the positive
    reading. Every successful run ends with just the specified record. -/
theorem run_offer (m : Made) (l : List (Hold 2)) (b : Bool)
    (x : StM m 1) (hx : x.2 = ∅) (y : StM m 1) :
    Executes (stepM m) (offer l b) x y →
      relative (doneTo l (m.outs 1 x.1)) (0,b) = true ∧ y.2 = {(0,b)} := by
  induction l generalizing x with
  | nil =>
    rintro ⟨z,⟨hz,ht⟩,h⟩
    have e : z = y := h
    subst y
    exact ⟨ht,by rw [hz]; simp [hx]⟩
  | cons k l ih =>
    rintro ⟨z,⟨hz,_⟩,h⟩
    subst z
    have v := ih (m.act 1 k x.1,x.2) hx h
    change relative (doneTo l (m.outs 1 (m.act 1 k x.1))) (0,b) = true ∧ _ at v
    rw [m.acts] at v
    exact v

theorem exists_offer (m : Made) (l : List (Hold 2)) (b : Bool)
    (x : StM m 1) (hx : x.2 = ∅)
    (t : relative (doneTo l (m.outs 1 x.1)) (0,b) = true) :
    ∃ y, Executes (stepM m) (offer l b) x y := by
  induction l generalizing x with
  | nil => exact ⟨(x.1,insert (0,b) x.2),_,⟨rfl,t⟩,rfl⟩
  | cons k l ih =>
    have v : relative (doneTo l (m.outs 1 (m.act 1 k x.1))) (0,b) = true := by
      rw [m.acts]
      exact t
    obtain ⟨y,h⟩ := ih (m.act 1 k x.1,x.2) hx v
    refine ⟨y,_,⟨rfl,?_⟩,h⟩
    intro i hi
    rw [hx] at hi
    exact (Finset.notMem_empty i hi).elim

theorem admits_iff (m : Made) (eps : NNReal) (x : StM m 1) (hx : x.2 = ∅)
    (l : List (Hold 2)) (b : Bool) :
    admits m eps x l b ↔ relative (doneTo l (m.outs 1 x.1)) (0,b) = true := by
  constructor
  · rintro ⟨⟨y,h⟩,_⟩
    exact (run_offer m l b x hx y h).1
  · intro t
    exact ⟨exists_offer m l b x hx t,(fixed_price eps l b).le⟩

theorem independent_of_common_rotation (m : Made) (eps : NNReal)
    (x y : StM m 1) (hx : x.2 = ∅) (hy : y.2 = ∅) (n : ℕ)
    (h : m.outs 1 y.1 = cknock^[n] (m.outs 1 x.1))
    (l : List (Hold 2)) (b : Bool) :
    admits m eps y l b ↔ admits m eps x l b := by
  rw [admits_iff m eps y hy,admits_iff m eps x hx,h,after_any_word]

theorem route (m : Made) :
    atEnd m stage0 = agree ∧ atEnd m stage1 = plusQ ∧ atEnd m crossed1 = minusQ ∧
    atEnd m plain2 = opposed ∧ atEnd m crossed2 = agree ∧
    atEnd m (plain2 ++ [turn]) = minusQ ∧ atEnd m (crossed2 ++ [turn]) = plusQ := by
  have e : relative (m.outs 1 (seatM m 1).1) = opposed := funext (seatM_reads m 1)
  simp only [atEnd,stage0,stage1,crossed1,plain2,crossed2,List.cons_append,List.nil_append,
    doneTo,List.foldl_cons,List.foldl_nil,turn_relative,cross_relative,e]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> funext ⟨j,b⟩ <;> fin_cases j <;> cases b <;> rfl

/-- Same terminal alignment on both routes. Admission differs in both
    directions, with an affirmative single-record witness for each. -/
theorem separate (m : Made) (eps : NNReal) :
    (∀ b, admits m eps (seatM m 1) (plain2 ++ [turn]) b ↔ b = true) ∧
    (∀ b, admits m eps (seatM m 1) (crossed2 ++ [turn]) b ↔ b = false) := by
  obtain ⟨_,_,_,_,_,a,b⟩ := route m
  constructor
  · intro j
    rw [admits_iff m eps _ rfl]
    change atEnd m _ (0,j) = true ↔ _
    rw [a]
    cases j <;> decide
  · intro j
    rw [admits_iff m eps _ rfl]
    change atEnd m _ (0,j) = true ↔ _
    rw [b]
    cases j <;> decide

end RawRotation
