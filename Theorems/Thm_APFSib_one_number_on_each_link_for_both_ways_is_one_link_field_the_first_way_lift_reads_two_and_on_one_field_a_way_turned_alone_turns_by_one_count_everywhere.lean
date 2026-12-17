/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-16; not gated, not reviewed)
name: APFSib_one_number_on_each_link_for_both_ways_is_one_link_field_the_first_way_lift_reads_two_and_on_one_field_a_way_turned_alone_turns_by_one_count_everywhere
title: One number on each link for both ways is one link field. The first-way lift reads two numbers on
 one link. On one link field the shared turn keeps it, and a way turned alone keeps it only when its count
 is one count everywhere.
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 22:03 Pacific: "derive answers", to the question whether the ruling
 of 27 November 13:31 puts the tube form on both ways' links. P5 and P6 (call 8) as worded in the proposed
 diff, version 5: "A link read as the number of the ways it carries acts as that number: crossing it
 multiplies by that number."
status: theorems on supplied definitions (APFOne.Quarter, call 33 as amended; APFOne.TubeForm). Reading
 P6 per link, as worded, is this seat's reading. Research under record 196; no count change.
statement: in words.
 1. The number a crossing multiplies by fixes the link's count of quarter turns.
 2. Both ways multiply by one number at every crossing exactly when their two link sets are one.
 3. The tube form on the first way with nought links on the second (the first-way lift) reads two
    numbers on one link; the tube form on both ways reads one.
 4. The shared turn, both ways turned at each place by one count with their links turned to match,
    keeps one link field.
 5. One way turned alone keeps one link field exactly when its count is the same across every step.
 6. On the grid, a count the same across every step is one count at every place.
 7. So on one link field a way turned alone is turned by one count everywhere.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Tactic.LinearCombination
import Definitions.Def_APFOne_TheQuarterTurnOneWorldAWaysNumberTurnedPlaceByPlaceAndTicksThatReadQuarterTurnLinks
import Definitions.Def_APFOne_TheTubeFormItsLinksAPlaceMovedAFieldMovedAWordMovedAndTheWeightAWordLeavesAtAnyPlace

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFSib.OneLinkField

open APFOne.Quarter

/-- 1. The number a crossing multiplies by fixes the link's count. -/
theorem the_number_a_crossing_multiplies_by_fixes_the_count (m n : ZMod 4)
    (h : ∀ v : Num4, APFSib.Links.iPow m v = APFSib.Links.iPow n v) : m = n := by
  have key : ∀ a b : ZMod 4,
      (APFSib.Links.iPow a ⟨1, 0, 0, 0⟩).r = (APFSib.Links.iPow b ⟨1, 0, 0, 0⟩).r →
      (APFSib.Links.iPow a ⟨1, 0, 0, 0⟩).x = (APFSib.Links.iPow b ⟨1, 0, 0, 0⟩).x → a = b := by
    decide
  exact key m n (congrArg Num4.r (h _)) (congrArg Num4.x (h _))

/-- 2. Both ways multiply by one number at every crossing exactly when their link sets are one. -/
theorem both_ways_read_one_number_at_every_crossing_iff_one_link_field (L : LinksQ × LinksQ) :
    (∀ (k : Fin 3) (p : V3) (v : Num4),
      APFSib.Links.iPow (L.1 k p) v = APFSib.Links.iPow (L.2 k p) v) ↔ L.1 = L.2 := by
  constructor
  · intro h
    funext k p
    exact the_number_a_crossing_multiplies_by_fixes_the_count _ _ (h k p)
  · intro h k p v
    rw [h]

/-- 3. The first-way lift reads two numbers on one link. -/
theorem the_first_way_lift_reads_two_numbers_on_one_link :
    ¬ ∀ (k : Fin 3) (p : V3) (v : Num4),
      APFSib.Links.iPow (APFOne.TubeForm.tubeFormLinks k p) v =
        APFSib.Links.iPow ((fun _ _ => 0 : LinksQ) k p) v := by
  rw [both_ways_read_one_number_at_every_crossing_iff_one_link_field
    (APFOne.TubeForm.tubeFormLinks, fun _ _ => 0)]
  intro h
  have e := congrFun (congrFun h 1) ⟨1, 0, 0⟩
  revert e
  decide

/-- 3. The tube form on both ways reads one number on every link. -/
theorem the_tube_form_on_both_ways_reads_one_number_on_every_link :
    ∀ (k : Fin 3) (p : V3) (v : Num4),
      APFSib.Links.iPow (APFOne.TubeForm.tubeFormLinks k p) v =
        APFSib.Links.iPow (APFOne.TubeForm.tubeFormLinks k p) v :=
  fun _ _ _ => rfl

/-- 4. The shared turn keeps one link field. -/
theorem the_shared_turn_keeps_one_link_field (g : V3 → ZMod 4) (L : LinksQ) :
    turnLinksOf true g (turnLinksOf false g (L, L)) = (turnLinksAll g L, turnLinksAll g L) :=
  rfl

/-- 4. On states: the shared turn of a state on one link field leaves it on one link field. -/
theorem the_shared_turn_of_a_state_keeps_one_link_field (g : V3 → ZMod 4) (x : SQ)
    (hx : x.2.1 = x.2.2) : (gaugeQ true g (gaugeQ false g x)).2.1 = (gaugeQ true g (gaugeQ false g x)).2.2 := by
  show turnLinksAll g x.2.1 = turnLinksAll g x.2.2
  rw [hx]

/-- 5. One way turned alone keeps one link field exactly when its count is the same across every step. -/
theorem one_way_turned_alone_keeps_one_link_field_iff (w : Bool) (g : V3 → ZMod 4) (L : LinksQ) :
    (turnLinksOf w g (L, L)).1 = (turnLinksOf w g (L, L)).2 ↔
      ∀ (k : Fin 3) (p : V3), g (APFPaper6.MarkGrid.ahead k p) = g p := by
  have key : turnLinksAll g L = L ↔ ∀ (k : Fin 3) (p : V3), g (APFPaper6.MarkGrid.ahead k p) = g p := by
    constructor
    · intro h k p
      have e := congrFun (congrFun h k) p
      simp only [turnLinksAll, APFSib.Links.turnLinks] at e
      linear_combination e
    · intro h
      funext k p
      simp only [turnLinksAll, APFSib.Links.turnLinks, h k p]
      ring
  cases w
  · show L = turnLinksAll g L ↔ _
    rw [eq_comm]
    exact key
  · exact key

/-- 6. A count on the whole numbers the same at each step up is one count. -/
theorem a_count_the_same_at_each_step_is_one_count (f : ℤ → ZMod 4) (h : ∀ a, f (a + 1) = f a) :
    ∀ a, f a = f 0 := by
  intro a
  refine Int.induction_on a rfl (fun i ih => ?_) (fun i ih => ?_)
  · rw [h]
    exact ih
  · rw [← ih, ← h (-(i : ℤ) - 1)]
    congr 1
    ring

/-- 6. On the grid, a count the same across every step is one count at every place. -/
theorem a_count_the_same_across_every_step_is_one_count_everywhere (g : V3 → ZMod 4)
    (h : ∀ (k : Fin 3) (p : V3), g (APFPaper6.MarkGrid.ahead k p) = g p) :
    ∀ p : V3, g p = g ⟨0, 0, 0⟩ := by
  intro p
  have hx : ∀ y z a, g ⟨a, y, z⟩ = g ⟨0, y, z⟩ := fun y z =>
    a_count_the_same_at_each_step_is_one_count (fun a => g ⟨a, y, z⟩) (fun a => h 0 ⟨a, y, z⟩)
  have hy : ∀ z b, g ⟨0, b, z⟩ = g ⟨0, 0, z⟩ := fun z =>
    a_count_the_same_at_each_step_is_one_count (fun b => g ⟨0, b, z⟩) (fun b => h 1 ⟨0, b, z⟩)
  have hz : ∀ c, g ⟨0, 0, c⟩ = g ⟨0, 0, 0⟩ :=
    a_count_the_same_at_each_step_is_one_count (fun c => g ⟨0, 0, c⟩) (fun c => h 2 ⟨0, 0, c⟩)
  calc g p = g ⟨p.x, p.y, p.z⟩ := rfl
    _ = g ⟨0, p.y, p.z⟩ := hx _ _ _
    _ = g ⟨0, 0, p.z⟩ := hy _ _
    _ = g ⟨0, 0, 0⟩ := hz _

/-- 7. On one link field, a way turned alone that keeps it is turned by one count everywhere. -/
theorem on_one_link_field_a_way_turned_alone_is_turned_by_one_count_everywhere
    (w : Bool) (g : V3 → ZMod 4) (L : LinksQ)
    (keep : (turnLinksOf w g (L, L)).1 = (turnLinksOf w g (L, L)).2) :
    ∀ p : V3, g p = g ⟨0, 0, 0⟩ :=
  a_count_the_same_across_every_step_is_one_count_everywhere g
    ((one_way_turned_alone_keeps_one_link_field_iff w g L).mp keep)

end APFSib.OneLinkField
