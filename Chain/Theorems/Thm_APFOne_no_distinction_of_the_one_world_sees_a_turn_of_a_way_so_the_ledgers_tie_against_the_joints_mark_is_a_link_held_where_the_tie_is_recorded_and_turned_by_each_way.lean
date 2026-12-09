/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_no_distinction_of_the_one_world_sees_a_turn_of_a_way_so_the_ledgers_tie_against_the_joints_mark_is_a_link_held_where_the_tie_is_recorded_and_turned_by_each_way
title: Derived in the one world: no distinction of the one world sees a turn of a way; the turn exchanges the joint's mark of the pair at its place and the way's own sides; so the ledger's tie read against the joint's mark is a link, held wherever the ledger records the tie, turned by each way and kept by both; the ledger's tie is the joint's mark read through it; no description a turn keeps fixes a way; and at the occupant the link is held even
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 05:41 Pacific: "We can derive those" (calls 29 and 30 of
 pass 227). A direction. No ruling. Def_APFOne_ATurnOfAWayAtAPlaceAndTheLinkReadOffTheLedgerAndTheJoint.
 Thm_APFOne_at_the_tie_one_way_turned_over_is_seen_with_two_links_added_every_turn_keeps_the_pair_read_through_a_link_no_kept_description_fixes_a_way_and_an_odd_loop_closes_a_side
 (the turn of one way exchanges the pair's sides and the way's own). Thm_APFOne_in_the_one_world_what_can_be_found_in_turn_from_the_occupants_tie_is_joint_by_the_tie_and_the_one_world_meets_every_declared_form.
 NOTE_gauge_on_the_occupant_2026-11-14: "Gauge is the set of moves that no kept record sees". Sib's finding,
 ledger version 9: on the ledger the tie is a record of its own.
status: Every statement is about the SUPPLIED one world and the SUPPLIED definitions named. Nothing is
 added to the one world and nothing is derived from the inputs. The link is held only where the ledger
 records the tie on one side; the grid's records of the tie are each at one place, so no link between two
 places is read off here. Whether a turn keeps what can follow is not typed.
statement: in words.
 1. No distinction of the one world sees a turn of a way at a place.
 2. The ledger's tie is not seen by a turn.
 3. A turn of either way at a place exchanges the sides of the joint's mark of the pair there.
 4. A turn of the first way at a place exchanges its own sides there; so does a turn of the second.
 5. The link, where held, is turned over by a turn of either way at its place.
 6. A turn of both ways at its place keeps the link.
 7. Where the link is held, the ledger's tie is the joint's mark read through the link.
 8. A link is held only where the ledger records the tie.
 9. No description that a turn of the first way keeps can fix that way's side at the place; nor for the
    second.
 10. At the occupant, the link at the tie's place in the context (0, 0) is held even; in every other
     context and at every other place no link is held.
 11. At the occupant with the first way turned, the link there is held odd, and the ledger's tie is
     unchanged.
 12. The one world meets every declared form, and 10 holds at its occupant.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. A joint record is not claimed to be, or to give, entanglement (ruling record of
 2026-11-17). Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_ATurnOfAWayAtAPlaceAndTheLinkReadOffTheLedgerAndTheJoint
import Theorems.Thm_APFOne_at_the_tie_one_way_turned_over_is_seen_with_two_links_added_every_turn_keeps_the_pair_read_through_a_link_no_kept_description_fixes_a_way_and_an_odd_loop_closes_a_side

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFOne.TheLink

/-- 1. No distinction of the one world sees a turn of a way at a place. -/
theorem no_distinction_of_the_one_world_sees_a_turn_of_a_way (g : Ctx) (D : Dist g) (w : Bool) (p : V3)
    (x : St g) : D.val (turnWayAt w p x) = D.val x := by
  obtain ⟨f, hf⟩ := D
  rcases hf with ⟨d, rfl⟩ | ⟨i, rfl⟩
  · cases d <;> rfl
  · rfl

/-- 2. The ledger's tie is not seen by a turn. -/
theorem the_ledgers_tie_is_not_seen_by_a_turn {g : Ctx} (c : GCtx) (p p' : V3) (u w : Bool) (x : St g) :
    tieRecorded c p' u (turnWayAt w p x) ↔ tieRecorded c p' u x := Iff.rfl

theorem the_joint_at_a_place_after_a_turn_there {g : Ctx} (w : Bool) (p : V3) (x : St g) :
    jointAt p (turnWayAt w p x) =
      if w then APFOne.TheRing.turnFirst (jointAt p x) else APFOne.TheRing.turnSecond (jointAt p x) := by
  cases w <;> simp [jointAt, turnWayAt]

/-- 3. A turn of either way at a place exchanges the sides of the joint's mark of the pair there. -/
theorem a_turn_of_either_way_exchanges_the_sides_of_the_joints_mark_at_its_place {g : Ctx} (w u : Bool)
    (p : V3) (x : St g) :
    APFPaper6.TwoWaysGrid.pairOpen u (jointAt p (turnWayAt w p x)) ↔
      APFPaper6.TwoWaysGrid.pairOpen (!u) (jointAt p x) := by
  rw [the_joint_at_a_place_after_a_turn_there]
  cases w
  · exact (APFOne.TheRing.turning_one_way_over_exchanges_the_sides_of_the_pair u _).2
  · exact (APFOne.TheRing.turning_one_way_over_exchanges_the_sides_of_the_pair u _).1

/-- 4. A turn of a way at a place exchanges its own sides there. -/
theorem a_turn_of_a_way_exchanges_its_own_sides_at_its_place {g : Ctx} (s : Bool) (p : V3) (x : St g) :
    (APFPaper6.TwoWays.firstOpen s (jointAt p (turnWayAt true p x)) ↔
        APFPaper6.TwoWays.firstOpen (!s) (jointAt p x)) ∧
      (APFPaper6.TwoWays.secondOpen s (jointAt p (turnWayAt false p x)) ↔
        APFPaper6.TwoWays.secondOpen (!s) (jointAt p x)) := by
  rw [the_joint_at_a_place_after_a_turn_there, the_joint_at_a_place_after_a_turn_there]
  exact ⟨(APFOne.TheRing.turning_one_way_over_exchanges_its_own_sides_and_leaves_the_others s _).1,
    (APFOne.TheRing.turning_one_way_over_exchanges_its_own_sides_and_leaves_the_others s _).2.2.1⟩

/-- 5. The link, where held, is turned over by a turn of either way at its place. -/
theorem the_link_is_turned_over_by_a_turn_of_either_way_at_its_place {g : Ctx} (c : GCtx) (p : V3)
    (l w : Bool) (x : St g) (h : LinkHeld c p l x) : LinkHeld c p (!l) (turnWayAt w p x) := by
  obtain ⟨u, m, h1, h2, ⟨hm1, hm2⟩, rfl⟩ := h
  refine ⟨u, !m, h1, h2, ⟨?_, ?_⟩, ?_⟩
  · rw [a_turn_of_either_way_exchanges_the_sides_of_the_joints_mark_at_its_place, Bool.not_not]
    exact hm1
  · rw [a_turn_of_either_way_exchanges_the_sides_of_the_joints_mark_at_its_place, Bool.not_not]
    exact hm2
  · cases u <;> cases m <;> rfl

/-- 6. A turn of both ways at its place keeps the link. -/
theorem a_turn_of_both_ways_keeps_the_link {g : Ctx} (c : GCtx) (p : V3) (l : Bool) (x : St g)
    (h : LinkHeld c p l x) : LinkHeld c p l (turnWayAt true p (turnWayAt false p x)) := by
  have := the_link_is_turned_over_by_a_turn_of_either_way_at_its_place c p _ true _
    (the_link_is_turned_over_by_a_turn_of_either_way_at_its_place c p l false x h)
  rwa [Bool.not_not] at this

/-- 7. Where the link is held, the ledger's tie is the joint's mark read through the link. -/
theorem where_the_link_is_held_the_ledgers_tie_is_the_joints_mark_read_through_it {g : Ctx} (c : GCtx)
    (p : V3) (l : Bool) (x : St g) (h : LinkHeld c p l x) :
    ∃ m, MarkDefinite m (jointAt p x) ∧ tieRecorded c p (xor l m) x := by
  obtain ⟨u, m, h1, -, hm, rfl⟩ := h
  refine ⟨m, hm, ?_⟩
  have : xor (xor u m) m = u := by cases u <;> cases m <;> rfl
  rw [this]
  exact h1

/-- 8. A link is held only where the ledger records the tie. -/
theorem a_link_is_held_only_where_the_ledger_records_the_tie {g : Ctx} (c : GCtx) (p : V3) (l : Bool)
    (x : St g) (h : LinkHeld c p l x) : ∃ u, tieRecorded c p u x := by
  obtain ⟨u, -, h1, -⟩ := h
  exact ⟨u, h1⟩

/-- 9. No description that a turn of a way keeps can fix that way's side at the place. -/
theorem no_description_a_turn_keeps_can_fix_a_ways_side {g : Ctx} (p : V3) (s : Bool) (P : St g → Prop) :
    ((∀ x, P x → P (turnWayAt true p x)) → (∀ x, P x → APFPaper6.TwoWays.firstOpen s (jointAt p x)) →
        ∀ x, P x → APFPaper6.TwoWays.firstOpen (!s) (jointAt p x)) ∧
      ((∀ x, P x → P (turnWayAt false p x)) →
        (∀ x, P x → APFPaper6.TwoWays.secondOpen s (jointAt p x)) →
        ∀ x, P x → APFPaper6.TwoWays.secondOpen (!s) (jointAt p x)) :=
  ⟨fun hP hs x hx => ((a_turn_of_a_way_exchanges_its_own_sides_at_its_place s p x).1).1 (hs _ (hP x hx)),
    fun hP hs x hx => ((a_turn_of_a_way_exchanges_its_own_sides_at_its_place s p x).2).1 (hs _ (hP x hx))⟩

theorem the_occupant_records_the_tie_only_at_its_place_in_context_zero_opposed (p0 : V3) (c : GCtx)
    (p : V3) (u : Bool) : tieRecorded c p u (occ p0) ↔ (c = (0, 0) ∧ p = p0 ∧ u = false) := by
  show decide (APFPaper6.TiedGrid.pairRec c p u = APFPaper6.TiedGrid.pairRec (0, 0) p0 false) = true ↔ _
  rw [decide_eq_true_iff]
  constructor
  · intro h
    simp only [APFPaper6.TiedGrid.pairRec, Sum.inr.injEq, Prod.mk.injEq] at h
    exact ⟨Prod.ext h.2.1 h.2.2.1, h.1, h.2.2.2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- 10. At the occupant the link at the tie's place in context (0, 0) is held even, and no other link. -/
theorem at_the_occupant_the_link_at_the_tie_is_held_even_and_no_other_link_is_held (p0 : V3) :
    LinkHeld (0, 0) p0 false (occ p0) ∧
      ∀ (c : GCtx) (p : V3) (l : Bool), LinkHeld c p l (occ p0) → c = (0, 0) ∧ p = p0 := by
  obtain ⟨h1, h2, -, -⟩ :=
    APFOne.ByTheTie.at_the_tie_only_the_side_opposed_can_be_gained_and_each_way_can_gain_either_side
  have hj : jointAt p0 (occ p0) = APFPaper6.TwoWays.singlet :=
    APFOne.ByTheTie.the_joint_at_the_tie_is_the_antisymmetric_joint p0
  refine ⟨⟨false, false, (the_occupant_records_the_tie_only_at_its_place_in_context_zero_opposed p0 _ _ _).2
      ⟨rfl, rfl, rfl⟩, fun h => ?_, ⟨by rw [hj]; exact h2, by rw [hj]; exact h1⟩, rfl⟩,
    fun c p l h => ?_⟩
  · have := ((the_occupant_records_the_tie_only_at_its_place_in_context_zero_opposed p0 _ _ _).1 h).2.2
    exact Bool.noConfusion this
  · obtain ⟨u, -, hu, -⟩ := h
    have := (the_occupant_records_the_tie_only_at_its_place_in_context_zero_opposed p0 _ _ _).1 hu
    exact ⟨this.1, this.2.1⟩

/-- 11. At the occupant with the first way turned, the link there is held odd, the ledger unchanged. -/
theorem at_the_occupant_with_the_first_way_turned_the_link_is_held_odd_and_the_ledger_unchanged (p0 : V3) :
    LinkHeld (0, 0) p0 true (turnWayAt true p0 (occ p0)) ∧
      (tieRecorded (0, 0) p0 false (turnWayAt true p0 (occ p0)) ↔ tieRecorded (0, 0) p0 false (occ p0)) :=
  ⟨the_link_is_turned_over_by_a_turn_of_either_way_at_its_place _ _ _ true _
      (at_the_occupant_the_link_at_the_tie_is_held_even_and_no_other_link_is_held p0).1, Iff.rfl⟩

/-- 12. The one world meets every declared form, and at its occupant the link at the tie is held even. -/
theorem the_one_world_meets_every_declared_form_and_at_its_occupant_the_link_is_held_even
    (C : NNReal) (hC : 1 ≤ C) (p0 : V3) :
    (SevenHold C (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC) p0 ∧
      APFB05.MarginalFloor (Context := Ctx) (D := Dist) (P := Pr) (R := Res) (Record := Rec)
        wholeRes calibration maint suff uses (fun _ _ => True)
        (fun g => ((cap C g : NNReal) : ℝ)) (fun _ => (1 : ℝ))) ∧
      LinkHeld (0, 0) p0 false (occ p0) :=
  ⟨the_one_world_meets_all_eight_declared_forms_in_every_context C hC p0,
    (at_the_occupant_the_link_at_the_tie_is_held_even_and_no_other_link_is_held p0).1⟩

end APFOne.TheLink
