/-
name: APFSEO_On_the_original_pair_no_word_reaches_the_half_and_half_stage_from_clear_places_without_a_record_whatever_the_states_on_the_way
title: On the original pair no word reaches the half and half stage from clear places without a record, whatever the states on the way
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What the rotating reference lets us ask" (Closet apf-seo/mobius-admission-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. unbilled: a place whose record is not paid has its side as before.
 2. drive, output_charge, relative_charge: an end where a ring's two outputs differ must have been paid for.
 3. live_start, no_silent_midpoint: from a clear start that exists.
note: On the original two-ring form as wires and readings. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ClearPlacesAndRingsWhoseTwoOutputsAgree
import Theorems.Thm_APFSEO_On_the_original_two_modulators_a_turn_of_one_ring_keeps_the_record_of_its_own_place_so_a_word_that_turns_both_pays_for_both_places
import Definitions.Def_APFSEO_TheTwoSingleTurnsAsWiresOfTheOriginalPairAndTheirCharge

set_option autoImplicit false

namespace WireCheck

open APFPaper1.Continuation APFMark.Inside APFMark.Wired LawsOfForm

open APFBuilder.OccupantRebuilt APFSib.K1Experiments

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open RingExperiment RawRotation

open APFMark.Words (keptFrag sidesOf step)

open APFSib.HeldRingWorld (place)

open APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

/-- Even when a word pays at the other place, this place needs its own record to change. -/
theorem unbilled {g k : APFMark.Inside.Ctx} (w : Word APFMark.Words.Fr g k) :
    ∀ (x : APFMark.Inside.St g) (y : APFMark.Inside.St k) (i : Fin (g.dims.1 + 1)),
      i ∉ keptByFragments (Rec := fun c => Fin (c.dims.1 + 1)) keptFrag g w →
      Executes step w x y → sidesOf k y i = sidesOf g x i := by
  induction w with
  | nil g =>
    intro x y i _ e
    have r : x = y := e
    rw [r]
  | cons f w ih =>
    intro x y i hn he
    obtain ⟨z,⟨_,hz⟩,hw⟩ := he
    cases f with
    | wire v =>
      have a : i ∉ keptFrag _ _ _ (APFMark.Words.Fr.wire _ v) := fun h => hn (Finset.mem_union_left _ h)
      have b := ih z y i (fun h => hn (Finset.mem_union_right _ h)) hw
      rw [b, hz]
      rw [APFMark.Words.what_a_wire_keeps] at a
      simp only [sidesOf,dif_pos i.isLt]
      exact Classical.byContradiction fun h => a ⟨x,h⟩
    | read j =>
      have b := ih z y i (fun h => hn (Finset.mem_union_right _ h)) hw
      rw [b, hz]
      rfl

theorem drive (r : MarkRing) :
    value (r.1.2 0) = decide (outR r false = outR r true) :=
  APFOccupant.HeldRing.the_side_is_read_off_the_two_outputs _ r.2

theorem output_charge (x y : Mem) (r : ofMarks.X 1) (hy : DrawnAs y r)
    (w : W) (run : Executes step w x y) (i : Fin 2)
    (hx : sidesOf G x i = false) (diff : ¬ equalGates (ofMarks.outs 1 r) i) :
    i ∈ charge w := by
  by_contra h
  have e := (unbilled w x y i h run).trans hx
  have u : value ((r i).1.2 0) = false := (drive _).trans (decide_eq_false diff)
  obtain ⟨h0,h1,rfl⟩ := hy
  have v : sidesOf G y i = (value (y.1 i) || !value (((ringsOf y h0 h1) i).1.2 0)) := by
    fin_cases i <;> rfl
  rw [v,u] at e
  simp at e

theorem relative_charge (x y : Mem) (r : ofMarks.X 1) (hy : DrawnAs y r)
    (w : W) (run : Executes step w x y) (hx : clearSides x)
    (diff : relative (ofMarks.outs 1 r) (0,false) ≠ relative (ofMarks.outs 1 r) (0,true)) :
    charge w ≠ ∅ := by
  intro h
  have both (i : Fin 2) : equalGates (ofMarks.outs 1 r) i := by
    by_contra ne
    have v := output_charge x y r hy w run i (hx i) ne
    rw [h] at v
    exact Finset.notMem_empty _ v
  apply diff
  let o := ofMarks.outs 1 r
  change (against (o (0,false)) (o (0,true)) (o (1,false)) (o (1,true))).1 =
    (against (o (0,false)) (o (0,true)) (o (1,false)) (o (1,true))).2
  have a : o (0,false) = o (0,true) := both 0
  have b : o (1,false) = o (1,true) := both 1
  rw [a,b]
  cases o (0,true) <;> cases o (1,true) <;> rfl

/-- Construct a representative of the launch readings. There is no assumption on
    the unspecified drawings in the abstract choice of seat. -/
theorem live_start :
    ∃ r : ofMarks.X 1, DrawnAs (pack r) r ∧ clearSides (pack r) ∧
      ofMarks.outs 1 r = place opposed := by
  obtain ⟨r,h⟩ := ofMarks.every 1 (place opposed)
  have e (i : Fin 2) : value ((r i).1.2 0) = true := by
    rw [drive]
    apply decide_eq_true
    change ofMarks.outs 1 r (i,false) = ofMarks.outs 1 r (i,true)
    rw [h]
    fin_cases i <;> rfl
  let q : ofMarks.X 1 := fun i => bare (r i)
  refine ⟨q,all_pairs _,?_,h⟩
  intro i
  have g : sidesOf G (pack q) i = (value Form.blank || ! value ((r i).1.2 0)) := by
    fin_cases i <;> rfl
  rw [g]
  rw [e]
  rfl

/-- Even rephasing the endpoint cannot supply a record-free relative quarter-turn
    on the entire launch fibre. Intermediate states need not be held. -/
theorem no_silent_midpoint :
    ∃ r : ofMarks.X 1, DrawnAs (pack r) r ∧ ofMarks.outs 1 r = place opposed ∧
      ∀ (w : W) (y : Mem) (v : ofMarks.X 1), Executes step w (pack r) y →
        DrawnAs y v →
        (relative (ofMarks.outs 1 v) = atEnd ofMarks (rotating stage1) ∨
         relative (ofMarks.outs 1 v) = atEnd ofMarks (rotating crossed1)) →
        charge w ≠ ∅ := by
  obtain ⟨r,hr,hs,ho⟩ := live_start
  refine ⟨r,hr,ho,?_⟩
  intro w y v he hv hm
  apply relative_charge _ _ _ hv _ he hs
  have rot (l : List (APFSib.HeldRingWorld.Hold 2)) :
      atEnd ofMarks (rotating l) = atEnd ofMarks l := rotating_reading _ _
  obtain ⟨_,a,b,_⟩ := route ofMarks
  rcases hm with h|h
  · rw [h,rot,a]
    decide
  · rw [h,rot,b]
    decide

end WireCheck
