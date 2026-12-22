/-
name: APFBuilder_the_old_lists_side_of_a_place_is_told_by_nothing_whether_two_sides_are_alike_is_told_and_drawing_one_ring_over_the_other_is_no_hold
title: The old list's side of a place is told by nothing, whether two sides are alike is told, and drawing one ring over the other is no hold
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, session EthanBrooke-01WrrBvu, 21 December 2026 (MSG builder 610), on the author's "yes" of 22:27 (record 250) and
 Sib 656 to 658; research, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. On memories at rest with neither place's own cell drawn, the common knock turns both places' sides over, and the state after it
    is the same object. So the old list's sides are not distinctions here.
 2. What is left of the two sides is whether the two inputs are alike. That is read off the new list.
 3. The two states at rest that the old list read alike (row 4020) are different objects here.
 4. Drawing one ring over the other is one wire of the original context. It brings different objects to one, and no hold does.
note: By item 4 a result in the old context that uses such a wire as a free step does not pass over by itself. Which rows do so is not looked up here. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_TheInputOfARingAndTheWireThatDrawsOneRingOverTheOther
import Theorems.Thm_APFBuilder_the_memory_of_two_modulators_at_rest_is_a_state_of_two_held_rings_with_no_mark_lost_and_every_hold_is_run_by_wires_of_the_original_context
import Definitions.Def_APFBuilder_HeldRingsMadeOfMarksTheOriginalMemoryAsTwoOfThemAndWhatItIsForWiresToRunAHold

set_option autoImplicit false

namespace APFBuilder.OccupantRebuilt

open LawsOfForm APFPaper1.Continuation APFB06 APFMark.Inside APFMark.Wired

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open APFSib.HeldRingWorld (Hold Rd)

section Old

variable (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

theorem the_drive_is_turned_over_by_a_knock (z : MarkRing) : drive (knockR z) = !drive z := by
  show (readsCell (knockIn cellIn z.1)).1 = _
  rw [a_knock_given_the_cell_reads_as_the_archives_knock]
  rfl

theorem the_drive_is_whether_the_outputs_are_alike (z : MarkRing) : drive z = (outR z false == outR z true) := by
  obtain ⟨z, hz⟩ := z
  have := (APFOccupant.HeldRing.held_iff (readsCell z)).1 hz
  show (readsCell z).1 = ((readsCell z).2 3 == (readsCell z).2 7)
  rcases this with e | e | e | e <;> rw [e] <;> rfl

/-- **18. The old list's side of a place is told by nothing.** On rooms at rest with neither place's own cell drawn, the
common knock turns both places' sides over, and the state after it is the same object. So the sides come off the list. -/
theorem the_old_sides_are_told_by_nothing (K : Finset (Rd 1)) (z : APFMark.Inside.St twoModulators) (h0 h1)
    (blank : ∀ i, value (z.1 i) = false) :
    ∃ k0 k1, APFB01.physicalClass (CtM ofMarks eps C 1) (ringsOf (knockFirst (knockSecond z)) k0 k1, K) =
        APFB01.physicalClass (CtM ofMarks eps C 1) (ringsOf z h0 h1, K) ∧
      ∀ i, APFMark.Inside.sideAt twoModulators.dims twoModulators.content i (knockFirst (knockSecond z)) =
        !APFMark.Inside.sideAt twoModulators.dims twoModulators.content i z := by
  obtain ⟨_, a0, a1, a⟩ := the_original_knocks_are_holds z h0 h1
  obtain ⟨⟨b0, b1, b⟩, _⟩ := the_original_knocks_are_holds (knockSecond z) a0 a1
  refine ⟨b0, b1, ?_, ?_⟩
  · have : ringsOf (knockFirst (knockSecond z)) b0 b1 = ofMarks.act 1 (commonHold 2) (ringsOf z h0 h1) := by
      rw [b, a]
      funext r
      rw [one_knock_acts, one_knock_acts]
      fin_cases r <;> rfl
    rw [this]
    exact the_common_knock_leaves_the_object ofMarks eps C 1 (ringsOf z h0 h1, K)
  · have f := (a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part (knockSecond z))
    have s := (a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part z)
    have d0 := the_drive_is_turned_over_by_a_knock ⟨firstOf z, h0⟩
    have d1 := the_drive_is_turned_over_by_a_knock ⟨secondOf z, h1⟩
    have e0 : (readsCell (firstOf (knockFirst (knockSecond z)))).1 = !(readsCell (firstOf z)).1 := by
      rw [f.1, s.2]; exact d0
    have e1 : (readsCell (secondOf (knockFirst (knockSecond z)))).1 = !(readsCell (secondOf z)).1 := by
      rw [f.2, s.1]; exact d1
    have own : ∀ i, (knockFirst (knockSecond z)).1 i = z.1 i := fun i => by
      have g0 : ∀ (w : APFMark.Inside.St twoModulators) i, (knockFirst w).1 i = w.1 i := fun w i => by
        fin_cases i <;> rfl
      have g1 : ∀ (w : APFMark.Inside.St twoModulators) i, (knockSecond w).1 i = w.1 i := fun w i => by
        fin_cases i <;> rfl
      exact (g0 _ i).trans (g1 z i)
    have side : ∀ (w : APFMark.Inside.St twoModulators),
        APFMark.Inside.sideAt twoModulators.dims twoModulators.content 0 w = (value (w.1 0) || !(readsCell (firstOf w)).1) ∧
        APFMark.Inside.sideAt twoModulators.dims twoModulators.content 1 w = (value (w.1 1) || !(readsCell (secondOf w)).1) :=
      fun w => ⟨rfl, rfl⟩
    intro i
    fin_cases i
    · show APFMark.Inside.sideAt _ _ 0 _ = !APFMark.Inside.sideAt _ _ 0 z
      rw [(side _).1, (side z).1, own, blank, e0]; simp
    · show APFMark.Inside.sideAt _ _ 1 _ = !APFMark.Inside.sideAt _ _ 1 z
      rw [(side _).2, (side z).2, own, blank, e1]; simp

/-- **19. What is left of the two sides is whether they are alike,** and that is read off the new list. -/
theorem whether_the_drives_are_alike_is_told (x : ofMarks.X 1) :
    (drive (x 0) == drive (x 1)) =
      (readAgainst (ofMarks.outs 1 x) (0, false) == readAgainst (ofMarks.outs 1 x) (0, true)) := by
  rw [the_drive_is_whether_the_outputs_are_alike, the_drive_is_whether_the_outputs_are_alike]
  show ((outR (x 0) false == outR (x 0) true) == (outR (x 1) false == outR (x 1) true)) =
    ((against (outR (x 0) false) (outR (x 0) true) (outR (x 1) false) (outR (x 1) true)).1 ==
      (against (outR (x 0) false) (outR (x 0) true) (outR (x 1) false) (outR (x 1) true)).2)
  generalize outR (x 0) false = a
  generalize outR (x 0) true = b
  generalize outR (x 1) false = c
  generalize outR (x 1) true = d
  revert a b c d; decide

include hC in
/-- **20. The two rooms that the old list read alike are told apart here** (Sib's two states at rest, row 4020). -/
theorem the_two_rooms_the_old_list_read_alike_are_told_apart (K : Finset (Rd 1)) :
    ∃ h0 h1 k0 k1, APFB01.physicalClass (CtM ofMarks eps C 1) (ringsOf (APFSib.TheOccupantOnFile.rest false) h0 h1, K) ≠
      APFB01.physicalClass (CtM ofMarks eps C 1) (ringsOf (APFSib.TheOccupantOnFile.rest true) k0 k1, K) := by
  have hold : ∀ b, APFPaper5.K1.SideAndRing.held (readsCell (firstOf (APFSib.TheOccupantOnFile.rest b))) ∧
      APFPaper5.K1.SideAndRing.held (readsCell (secondOf (APFSib.TheOccupantOnFile.rest b))) := by
    intro b
    constructor <;> (show eightStep _ _ = _; funext i; revert i b; decide)
  refine ⟨(hold false).1, (hold false).2, (hold true).1, (hold true).2, fun e => ?_⟩
  have := congrFun ((same_object_iff_read_alike ofMarks eps C hC 1 K _ _).1 e) (0, false)
  have far : ∀ b, readAgainst (ofMarks.outs 1 (ringsOf (APFSib.TheOccupantOnFile.rest b) (hold b).1 (hold b).2)) (0, false) =
      (against ((readsCell (firstOf (APFSib.TheOccupantOnFile.rest b))).2 3) ((readsCell (firstOf (APFSib.TheOccupantOnFile.rest b))).2 7)
        ((readsCell (secondOf (APFSib.TheOccupantOnFile.rest b))).2 3) ((readsCell (secondOf (APFSib.TheOccupantOnFile.rest b))).2 7)).1 :=
    fun b => rfl
  have := (far false).symm.trans (this.trans (far true))
  revert this
  decide

theorem the_copy (z : APFMark.Inside.St twoModulators) (h1) :
    ∃ k0 k1, ringsOf (runWire twoModulators.dims copyWire z) k0 k1 = fun _ => ⟨secondOf z, h1⟩ := by
  have f : firstOf (runWire twoModulators.dims copyWire z) = secondOf z := by
    refine Prod.ext (funext fun i => rfl) (funext fun j => ?_)
    fin_cases j <;> rfl
  have s : secondOf (runWire twoModulators.dims copyWire z) = secondOf z := by
    refine Prod.ext (funext fun i => rfl) (funext fun j => ?_)
    fin_cases j <;> rfl
  refine ⟨by rw [f]; exact h1, by rw [s]; exact h1, funext fun r => ?_⟩
  fin_cases r
  · exact Subtype.ext f
  · exact Subtype.ext s

include hC in
/-- **21. Drawing one ring over the other is no free step here.** It takes rooms that are told apart to one object, and no
hold does. In the old context it is a wire like any other. -/
theorem drawing_one_ring_over_the_other_is_no_hold (K : Finset (Rd 1)) :
    ¬ ∃ h : Hold 2, ∀ x : ofMarks.X 1, APFB01.physicalClass (CtM ofMarks eps C 1) (ofMarks.act 1 h x, K) =
      APFB01.physicalClass (CtM ofMarks eps C 1) ((fun _ => x 1 : ofMarks.X 1), K) := by
  rintro ⟨h, e⟩
  obtain ⟨x, _, hx⟩ := every_combination ofMarks 1 fun _ => true
  obtain ⟨y, _, hy⟩ := every_combination ofMarks 1 fun _ => false
  have same : APFB01.physicalClass (CtM ofMarks eps C 1) ((fun _ => x 1 : ofMarks.X 1), K) =
      APFB01.physicalClass (CtM ofMarks eps C 1) ((fun _ => y 1 : ofMarks.X 1), K) := by
    refine (same_object_iff_read_alike ofMarks eps C hC 1 K _ _).2 ?_
    have c : ∀ (z : MarkRing) (p : Rd 1), readAgainst (ofMarks.outs 1 (fun _ => z : ofMarks.X 1)) p = false := by
      intro z p
      show (if p.2 then (against (outR z false) (outR z true) (outR z false) (outR z true)).2
        else (against (outR z false) (outR z true) (outR z false) (outR z true)).1) = false
      generalize outR z false = a
      generalize outR z true = b
      generalize p.2 = q
      revert a b q; decide
    funext p
    rw [c, c]
  have := (a_hold_keeps_different_objects_different ofMarks eps C hC 1 K h x y).1 ((e x).trans (same.trans (e y).symm))
  have := congrFun ((same_object_iff_read_alike ofMarks eps C hC 1 K x y).1 this) (0, false)
  rw [hx, hy] at this
  cases this

end Old

end APFBuilder.OccupantRebuilt
