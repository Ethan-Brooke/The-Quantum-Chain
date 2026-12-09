/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_at_the_tie_one_way_turned_over_is_seen_with_two_links_added_every_turn_keeps_the_pair_read_through_a_link_no_kept_description_fixes_a_way_and_an_odd_loop_closes_a_side
title: At the one world's tie, one way turned over is seen and both turned over are not; with two links added between the two ways, a turn at each way keeps the pair read through either link and the loop, turns that way's own sides, so no description every turn keeps can fix a way; and with the loop odd the pair read through the two links cannot be held at one side
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 05:31 Pacific: "Let's bring in the ring". A direction. No ruling.
 Def_APFOne_TheTieWithLinksAWayTurnedOverAndThePairReadThroughALink. Thm_APFB06_on_a_ring_with_a_turn_at_each_member_no_record_that_every_turn_keeps_can_give_a_member_a_side_the_loop_is_held_with_every_member_raw_and_an_odd_loop_leaves_no_section
 (the ring, for its shape). Thm_APFOne_in_the_one_world_what_can_be_found_in_turn_from_the_occupants_tie_is_joint_by_the_tie_and_the_one_world_meets_every_declared_form
 (the_joint_at_the_tie_is_the_antisymmetric_joint). NOTE_gauge_on_the_occupant_2026-11-14 (GQL-1 and GQL-2
 as quoted there).
status: Statements 1 to 3 are about the one world's joint as it is. Statements 4 to 9 are about the tie
 with two SUPPLIED links added; the links are not in the one world. Nothing is derived from the inputs.
 The shape matched is that of a lattice gauge theory with two values on a loop of two links, on general
 knowledge; nothing here is a gauge group or a field.
statement: in words.
 1. Turning one way over exchanges the two sides of the mark of the pair, and that way's own sides, and
    leaves the other way's sides.
 2. At the tie, one way turned over is seen: afterwards only the side alike can be gained.
 3. At the tie, both turned over is not seen: the tie goes to minus itself, still opposed only.
 4. With links, a turn at either way keeps what can be gained on the pair read through each link, and
    keeps the loop.
 5. With links, a turn at a way exchanges what that way can gain.
 6. No description that the turn at a way keeps can fix that way's side: wherever it lets one side be
    gained, it lets the other.
 7. At the one world's tie with even links, the pair read through either link is opposed only, the loop
    is even, and each way can gain either side.
 8. With the links differing, the pair read through one is opposed only and through the other alike only.
 9. With the loop odd, the pair read through the two links cannot be held at one side, save by the joint
    nought.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. A joint record is not claimed to be, or to give, entanglement (ruling record of
 2026-11-17).
-/
import Definitions.Def_APFOne_TheTieWithLinksAWayTurnedOverAndThePairReadThroughALink
import Theorems.Thm_APFOne_in_the_one_world_what_can_be_found_in_turn_from_the_occupants_tie_is_joint_by_the_tie_and_the_one_world_meets_every_declared_form

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.TwoWays

namespace APFOne.TheRing

theorem turnFirst_eq (J : Joint2) : turnFirst J = (J.2, J.1) := by
  refine Prod.ext ?_ ?_ <;> ext <;>
    simp [turnFirst, actFirst, cmul, APFPaper6.TurnRule3.nadd]

theorem turnSecond_eq (J : Joint2) :
    turnSecond J = (⟨J.1.y, J.1.z, J.1.r, J.1.x⟩, ⟨J.2.y, J.2.z, J.2.r, J.2.x⟩) := by
  refine Prod.ext ?_ ?_ <;> ext <;>
    simp [turnSecond, actSecond, opOn, cmul, APFPaper6.TurnRule3.nadd]

theorem gainPair_zero_iff (u : Bool) (J : Joint2) :
    APFPaper6.TwoWaysGrid.gainPair u J = APFPaper6.TwoWaysGrid.zeroJ ↔
      (if u then (J.1.r = 0 ∧ J.1.x = 0 ∧ J.2.y = 0 ∧ J.2.z = 0)
       else (J.1.y = 0 ∧ J.1.z = 0 ∧ J.2.r = 0 ∧ J.2.x = 0)) := by
  cases u <;> simp [APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.zeroJ, Prod.ext_iff,
    Num4.ext_iff] <;> tauto

/-- 1. Turning one way over exchanges the two sides of the mark of the pair. -/
theorem turning_one_way_over_exchanges_the_sides_of_the_pair (u : Bool) (J : Joint2) :
    (APFPaper6.TwoWaysGrid.pairOpen u (turnFirst J) ↔ APFPaper6.TwoWaysGrid.pairOpen (!u) J) ∧
      (APFPaper6.TwoWaysGrid.pairOpen u (turnSecond J) ↔ APFPaper6.TwoWaysGrid.pairOpen (!u) J) := by
  simp only [APFPaper6.TwoWaysGrid.pairOpen, ne_eq, gainPair_zero_iff, turnFirst_eq, turnSecond_eq]
  cases u <;> simp <;> tauto

/-- 1, continued. Turning one way over exchanges that way's own sides and leaves the other's. -/
theorem turning_one_way_over_exchanges_its_own_sides_and_leaves_the_others (s : Bool) (J : Joint2) :
    (firstOpen s (turnFirst J) ↔ firstOpen (!s) J) ∧ (secondOpen s (turnFirst J) ↔ secondOpen s J) ∧
      (secondOpen s (turnSecond J) ↔ secondOpen (!s) J) ∧ (firstOpen s (turnSecond J) ↔ firstOpen s J) := by
  rw [turnFirst_eq, turnSecond_eq]
  cases s <;> simp [firstOpen, secondOpen, APFPaper6.MarkWorld.SideOpen, Num4.ext_iff] <;> tauto

/-- 2. At the tie, one way turned over is seen: afterwards only the side alike can be gained. -/
theorem at_the_tie_one_way_turned_over_is_seen :
    APFPaper6.TwoWaysGrid.pairOpen true (turnFirst singlet) ∧
      ¬ APFPaper6.TwoWaysGrid.pairOpen false (turnFirst singlet) := by
  simp [APFPaper6.TwoWaysGrid.pairOpen, gainPair_zero_iff, turnFirst_eq, singlet]

/-- 3. At the tie, both turned over is not seen: the tie goes to minus itself, still opposed only. -/
theorem at_the_tie_both_turned_over_is_not_seen :
    turnFirst (turnSecond singlet) = jcmul (-1) 0 singlet ∧
      ¬ APFPaper6.TwoWaysGrid.pairOpen true (turnFirst (turnSecond singlet)) ∧
      APFPaper6.TwoWaysGrid.pairOpen false (turnFirst (turnSecond singlet)) := by
  have e : turnFirst (turnSecond singlet) = jcmul (-1) 0 singlet := by
    rw [turnFirst_eq, turnSecond_eq]
    refine Prod.ext ?_ ?_ <;> ext <;> simp [singlet, jcmul, cmul]
  refine ⟨e, ?_, ?_⟩ <;> rw [e] <;>
    simp [APFPaper6.TwoWaysGrid.pairOpen, gainPair_zero_iff, singlet, jcmul, cmul]

/-- 4. With links, a turn at either way keeps the pair read through each link, and the loop. -/
theorem a_turn_at_a_way_keeps_the_pair_read_through_each_link_and_the_loop (w : Bool) (k : Fin 2)
    (u : Bool) (E : Linked) :
    (stringOpen k u (turnAt w E) ↔ stringOpen k u E) ∧ loopOf (turnAt w E) = loopOf E := by
  constructor
  · unfold stringOpen turnAt
    have hx : xor u (!E.2 k) = !(xor u (E.2 k)) := by cases u <;> cases E.2 k <;> rfl
    cases w
    · simp only [Bool.false_eq_true, if_false, hx]
      rw [(turning_one_way_over_exchanges_the_sides_of_the_pair _ E.1).2, Bool.not_not]
    · simp only [if_true, hx]
      rw [(turning_one_way_over_exchanges_the_sides_of_the_pair _ E.1).1, Bool.not_not]
  · show xor (!E.2 0) (!E.2 1) = xor (E.2 0) (E.2 1)
    cases E.2 0 <;> cases E.2 1 <;> rfl

/-- 5. With links, a turn at a way exchanges what that way can gain. -/
theorem a_turn_at_a_way_exchanges_what_it_can_gain (w s : Bool) (E : Linked) :
    wayOpen w s (turnAt w E) ↔ wayOpen w (!s) E := by
  cases w
  · simp only [wayOpen, turnAt, Bool.false_eq_true, if_false]
    exact (turning_one_way_over_exchanges_its_own_sides_and_leaves_the_others s E.1).2.2.1
  · simp only [wayOpen, turnAt, if_true]
    exact (turning_one_way_over_exchanges_its_own_sides_and_leaves_the_others s E.1).1

/-- 6. No description that the turn at a way keeps can fix that way's side. -/
theorem no_description_the_turn_keeps_can_fix_a_ways_side (w s : Bool) (P : Linked → Prop)
    (hP : ∀ E, P E → P (turnAt w E)) (hs : ∀ E, P E → wayOpen w s E) (E : Linked) (hE : P E) :
    wayOpen w (!s) E :=
  (a_turn_at_a_way_exchanges_what_it_can_gain w s E).1 (hs _ (hP E hE))

/-- 7. At the one world's tie with even links: the pair read through either link is opposed only, the
loop is even, and each way can gain either side. -/
theorem at_the_one_worlds_tie_with_even_links_the_pair_is_opposed_through_both_and_each_way_is_raw
    (p0 : V3) :
    (∀ k : Fin 2, ¬ stringOpen k true (APFOne.ByTheTie.jointAtTheTie p0, fun _ => false) ∧
        stringOpen k false (APFOne.ByTheTie.jointAtTheTie p0, fun _ => false)) ∧
      loopOf (APFOne.ByTheTie.jointAtTheTie p0, fun _ => false) = false ∧
      ∀ w s, wayOpen w s (APFOne.ByTheTie.jointAtTheTie p0, fun _ => false) := by
  rw [APFOne.ByTheTie.the_joint_at_the_tie_is_the_antisymmetric_joint]
  obtain ⟨h1, h2, h3, h4⟩ :=
    APFOne.ByTheTie.at_the_tie_only_the_side_opposed_can_be_gained_and_each_way_can_gain_either_side
  refine ⟨fun k => ⟨?_, ?_⟩, rfl, fun w s => ?_⟩
  · simpa [stringOpen] using h1
  · simpa [stringOpen] using h2
  · cases w
    · simpa [wayOpen] using h4 s
    · simpa [wayOpen] using h3 s

/-- 8. With the links differing, the pair read through one is opposed only and through the other alike
only. -/
theorem with_the_links_differing_the_pair_is_opposed_through_one_and_alike_through_the_other :
    (¬ stringOpen 0 true (singlet, ![false, true]) ∧ stringOpen 0 false (singlet, ![false, true])) ∧
      (stringOpen 1 true (singlet, ![false, true]) ∧ ¬ stringOpen 1 false (singlet, ![false, true])) ∧
      loopOf (singlet, ![false, true]) = true := by
  obtain ⟨h1, h2, -, -⟩ :=
    APFOne.ByTheTie.at_the_tie_only_the_side_opposed_can_be_gained_and_each_way_can_gain_either_side
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, rfl⟩ <;> simp [stringOpen] <;> assumption

/-- 9. With the loop odd, the pair read through the two links cannot be held at one side, save by the
joint nought. -/
theorem with_the_loop_odd_the_pair_through_the_two_links_cannot_be_held_at_one_side (E : Linked)
    (hloop : loopOf E = true) (u : Bool) (h0 : ¬ stringOpen 0 u E) (h1 : ¬ stringOpen 1 u E) :
    E.1 = APFPaper6.TwoWaysGrid.zeroJ := by
  obtain ⟨J, l⟩ := E
  simp only [loopOf] at hloop
  simp only [stringOpen, APFPaper6.TwoWaysGrid.pairOpen, not_not, gainPair_zero_iff] at h0 h1
  show J = _
  have hl1 : l 1 = !l 0 := by
    revert hloop
    cases l 0 <;> cases l 1 <;> decide
  rw [hl1] at h1
  cases u <;> cases hl : l 0 <;> simp [hl] at h0 h1 <;>
    simp [APFPaper6.TwoWaysGrid.zeroJ, Prod.ext_iff, Num4.ext_iff] <;> tauto

end APFOne.TheRing
