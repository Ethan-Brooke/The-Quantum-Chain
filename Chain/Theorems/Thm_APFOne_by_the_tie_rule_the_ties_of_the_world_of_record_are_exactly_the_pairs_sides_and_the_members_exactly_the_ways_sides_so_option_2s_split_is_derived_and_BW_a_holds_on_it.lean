/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-02; not gated, not reviewed,
 not released)
name: APFOne_by_the_tie_rule_the_ties_of_the_world_of_record_are_exactly_the_pairs_sides_and_the_members_exactly_the_ways_sides_so_option_2s_split_is_derived_and_BW_a_holds_on_it
title: Derived in the world of record: by the tie rule, its ties are exactly the pair's sides and the members of each way exactly that way's sides; so option 2's split of members and ties, named by hand on 28 November, is the rule's, and with it BW (a) holds
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-02 19:54 Pacific: "lets derive it", of the tie rule left open by the
 ruling record of call 80 (ruled (b1), 19:47). The rule: Def_APFOne_TheTieRuleATieIsADistinctionWhoseSidesATurnOf
 EachWayExchangesAndAMemberOneWhoseSidesOnlyItsOwnWaysTurnExchanges. The turn of one way over, and what it exchanges
 and leaves at a joint (APFOne.TheRing, 27 November). Option 2 as typed: tiedLinked, whose members are the ways' sides
 (28 November), tiedGridT, whose ties are the pair's sides, and BW (a) under it in the world of record (theorem 7 of
 the call 80 file, under_option_2_the_world_of_record_meets_bw_a).
status: Every statement is about the SUPPLIED world of record and the definitions named. Nothing is added to the
 world. The rule is a definition, not a theorem; what is derived is which candidate distinctions it makes ties and
 which members.
statement: in words.
 1. A turn of either way at a place exchanges the sides of that way's own side there.
 2. A turn of either way at a place exchanges the sides of the pair there.
 3. No turn of the second way changes what can be made of a side of the first; and the other way round.
 4. Neither side of a way can be made exactly where the other can, at every state: the two sides differ somewhere.
 5. So a way's side is turned by its own way and by no turn of the other.
 6. The ties are exactly the pair's sides.
 7. The members of a way are exactly that way's sides.
 8. Every candidate distinction is a tie or a member of a way, and none is both.
 9. The rule's members are tiedLinked's members and its ties are tiedGridT's ties: option 2's split is the rule's.
 10. By the rule, with option 2's price, BW (a) holds in the world of record for every capacity of at least 3.
note: The rule names no price, record or BW: it reads the world's turns and makings only. Ruling record of call 80:
 the pair's side is a distinction for B06; for BW (a) it is a tie. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses,
 is discharged. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheTieRuleATieIsADistinctionWhoseSidesATurnOfEachWayExchangesAndAMemberOneWhoseSidesOnlyItsOwnWaysTurnExchanges
import Definitions.Def_APFB07Target_TheTieAsTheLinkAFamilyIsItsMembersAndItsTiesBWaCountsMembersAndTheTiedGridWithThePairsSidesAsItsTies
import Theorems.Thm_APFOne_at_the_tie_one_way_turned_over_is_seen_with_two_links_added_every_turn_keeps_the_pair_read_through_a_link_no_kept_description_fixes_a_way_and_an_odd_loop_closes_a_side
import Theorems.Thm_APFB07Target_call_80_with_the_pairs_side_a_distinction_the_world_of_record_prices_a_family_by_its_count_and_fails_BW_a_at_every_context_and_with_the_pairs_record_the_link_it_meets_BW_a

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFOne.TieRule

open APFOne.TheLink APFPaper6.TwoWays

theorem firstOpen_after_turnFirst (s : Bool) (J : Joint2) :
    firstOpen s (APFOne.TheRing.turnFirst J) ↔ firstOpen (!s) J :=
  (APFOne.TheRing.turning_one_way_over_exchanges_its_own_sides_and_leaves_the_others s J).1

theorem secondOpen_after_turnFirst (s : Bool) (J : Joint2) :
    secondOpen s (APFOne.TheRing.turnFirst J) ↔ secondOpen s J :=
  (APFOne.TheRing.turning_one_way_over_exchanges_its_own_sides_and_leaves_the_others s J).2.1

theorem secondOpen_after_turnSecond (s : Bool) (J : Joint2) :
    secondOpen s (APFOne.TheRing.turnSecond J) ↔ secondOpen (!s) J :=
  (APFOne.TheRing.turning_one_way_over_exchanges_its_own_sides_and_leaves_the_others s J).2.2.1

theorem firstOpen_after_turnSecond (s : Bool) (J : Joint2) :
    firstOpen s (APFOne.TheRing.turnSecond J) ↔ firstOpen s J :=
  (APFOne.TheRing.turning_one_way_over_exchanges_its_own_sides_and_leaves_the_others s J).2.2.2

theorem pairOpen_after_turnFirst (u : Bool) (J : Joint2) :
    APFPaper6.TwoWaysGrid.pairOpen u (APFOne.TheRing.turnFirst J) ↔ APFPaper6.TwoWaysGrid.pairOpen (!u) J :=
  (APFOne.TheRing.turning_one_way_over_exchanges_the_sides_of_the_pair u J).1

theorem pairOpen_after_turnSecond (u : Bool) (J : Joint2) :
    APFPaper6.TwoWaysGrid.pairOpen u (APFOne.TheRing.turnSecond J) ↔ APFPaper6.TwoWaysGrid.pairOpen (!u) J :=
  (APFOne.TheRing.turning_one_way_over_exchanges_the_sides_of_the_pair u J).2

/-- 1. A turn of either way at a place exchanges the sides of that way's own side there. -/
theorem a_ways_turn_exchanges_its_own_sides {g : Ctx} (w : Bool) (p : V3) (s : Bool) :
    Exchanges (turnWayAt (g := g) w p) (Sum.inl (w, p, s)) := by
  intro x
  cases w
  · show APFPaper6.TwoWaysGrid.openSecondAt p s (turnWayAt false p x).1.2 ↔
      APFPaper6.TwoWaysGrid.openSecondAt p (!s) x.1.2
    simp only [APFPaper6.TwoWaysGrid.openSecondAt, turnWayAt, Bool.false_eq_true, if_false, if_true]
    exact exists_congr fun q => secondOpen_after_turnSecond s _
  · show APFPaper6.TwoWaysGrid.openFirstAt p s (turnWayAt true p x).1.2 ↔
      APFPaper6.TwoWaysGrid.openFirstAt p (!s) x.1.2
    simp only [APFPaper6.TwoWaysGrid.openFirstAt, turnWayAt, if_true]
    exact exists_congr fun q => firstOpen_after_turnFirst s _

/-- 2. A turn of either way at a place exchanges the sides of the pair there. -/
theorem a_ways_turn_exchanges_the_pairs_sides {g : Ctx} (w : Bool) (p : V3) (u : Bool) :
    Exchanges (turnWayAt (g := g) w p) (Sum.inr (p, u)) := by
  intro x
  show APFPaper6.TwoWaysGrid.openPairAt p u (turnWayAt w p x).1.2 ↔
    APFPaper6.TwoWaysGrid.openPairAt p (!u) x.1.2
  cases w
  · simp only [APFPaper6.TwoWaysGrid.openPairAt, turnWayAt, Bool.false_eq_true, if_false, if_true]
    exact pairOpen_after_turnSecond u _
  · simp only [APFPaper6.TwoWaysGrid.openPairAt, turnWayAt, if_true]
    exact pairOpen_after_turnFirst u _

/-- 3. No turn of the other way changes what can be made of a way's side. -/
theorem the_other_ways_turn_leaves_a_ways_side {g : Ctx} (w : Bool) (q p : V3) (s : Bool) (x : St g) :
    CanMake (Sum.inl (w, p, s)) (turnWayAt (!w) q x) ↔ CanMake (Sum.inl (w, p, s)) x := by
  cases w
  · show APFPaper6.TwoWaysGrid.openSecondAt p s (turnWayAt true q x).1.2 ↔
      APFPaper6.TwoWaysGrid.openSecondAt p s x.1.2
    simp only [APFPaper6.TwoWaysGrid.openSecondAt, turnWayAt, if_true]
    refine exists_congr fun p' => ?_
    split_ifs
    · exact secondOpen_after_turnFirst s _
    · exact Iff.rfl
  · show APFPaper6.TwoWaysGrid.openFirstAt p s (turnWayAt false q x).1.2 ↔
      APFPaper6.TwoWaysGrid.openFirstAt p s x.1.2
    simp only [APFPaper6.TwoWaysGrid.openFirstAt, turnWayAt, Bool.false_eq_true, if_false]
    refine exists_congr fun q' => ?_
    split_ifs
    · exact firstOpen_after_turnSecond s _
    · exact Iff.rfl

/-- 4. The two sides of a way's side differ somewhere: at a state whose every joint has a part for the first way
on the side alike and none on the other. -/
theorem a_ways_two_sides_differ_somewhere {g : Ctx} (w : Bool) (p : V3) (s : Bool) :
    ¬ ∀ x : St g, CanMake (Sum.inl (w, p, s)) x ↔ CanMake (otherSide (Sum.inl (w, p, s))) x := by
  intro h
  let x0 : St g :=
    ((fun _ => false, fun _ _ => (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)),
      (fun _ => LawsOfForm.Form.blank, fun _ => LawsOfForm.Form.blank))
  have h0 := h x0
  cases w <;> cases s <;>
    simp [x0, CanMake, mkOf, otherSide, APFPaper6.TiedGrid.runs, APFPaper6.TwoWaysGrid.openAt,
      APFPaper6.TwoWaysGrid.openFirstAt, APFPaper6.TwoWaysGrid.openSecondAt, firstOpen, secondOpen,
      APFPaper6.MarkWorld.SideOpen] at h0 <;>
    exact h0.false p

/-- 5. A way's side is turned by its own way and by no turn of the other. -/
theorem a_ways_side_is_turned_by_its_own_way_only {g : Ctx} (w w' : Bool) (p : V3) (s : Bool) :
    TurnedBy (g := g) w (Sum.inl (w', p, s)) ↔ w = w' := by
  constructor
  · rintro ⟨q, hq⟩
    by_contra hne
    have hw : w = !w' := by cases w <;> cases w' <;> simp_all
    subst hw
    exact a_ways_two_sides_differ_somewhere w' p s fun x =>
      (the_other_ways_turn_leaves_a_ways_side w' q p s x).symm.trans (hq x)
  · rintro rfl
    exact ⟨p, a_ways_turn_exchanges_its_own_sides w p s⟩

/-- 5, continued. The pair's side is turned by each way. -/
theorem the_pairs_side_is_turned_by_each_way {g : Ctx} (w : Bool) (k : V3 × Bool) :
    TurnedBy (g := g) w (Sum.inr k) :=
  ⟨k.1, a_ways_turn_exchanges_the_pairs_sides w k.1 k.2⟩

/-- 6. The ties are exactly the pair's sides. -/
theorem the_ties_are_exactly_the_pairs_sides {g : Ctx} (d : APFPaper6.TiedGrid.Dn) :
    IsTie (g := g) d ↔ ∃ k : V3 × Bool, d = Sum.inr k := by
  rcases d with ⟨w', p, s⟩ | k
  · simp only [IsTie, a_ways_side_is_turned_by_its_own_way_only, reduceCtorEq, exists_false, iff_false]
    rintro ⟨h1, h2⟩
    exact absurd (h1.trans h2.symm) (by decide)
  · exact ⟨fun _ => ⟨k, rfl⟩, fun _ => ⟨the_pairs_side_is_turned_by_each_way true k,
      the_pairs_side_is_turned_by_each_way false k⟩⟩

/-- 7. The members of a way are exactly that way's sides. -/
theorem the_members_of_a_way_are_exactly_its_sides {g : Ctx} (w : Bool) (d : APFPaper6.TiedGrid.Dn) :
    IsMemberOf (g := g) w d ↔ ∃ (p : V3) (s : Bool), d = Sum.inl (w, p, s) := by
  rcases d with ⟨w', p, s⟩ | k
  · constructor
    · rintro ⟨h1, -⟩
      rw [a_ways_side_is_turned_by_its_own_way_only] at h1
      subst h1
      exact ⟨p, s, rfl⟩
    · rintro ⟨p', s', h⟩
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨hw, -, -⟩ := h
      subst hw
      refine ⟨(a_ways_side_is_turned_by_its_own_way_only _ _ _ _).2 rfl, ?_⟩
      rw [a_ways_side_is_turned_by_its_own_way_only]
      exact Bool.not_ne_self _
  · simp only [IsMemberOf, reduceCtorEq, exists_false, iff_false, not_and, not_not]
    intro _
    exact the_pairs_side_is_turned_by_each_way (!w) k

/-- 8. Every candidate distinction is a tie or a member of a way, and none is both. -/
theorem every_candidate_is_a_tie_or_a_member_and_none_is_both {g : Ctx} (d : APFPaper6.TiedGrid.Dn) :
    (IsTie (g := g) d ∨ ∃ w, IsMemberOf (g := g) w d) ∧ ∀ w, ¬ (IsTie (g := g) d ∧ IsMemberOf (g := g) w d) := by
  refine ⟨?_, fun w ⟨ht, hm⟩ => ?_⟩
  · rcases d with ⟨w', p, s⟩ | k
    · exact Or.inr ⟨w', (the_members_of_a_way_are_exactly_its_sides w' _).2 ⟨p, s, rfl⟩⟩
    · exact Or.inl ((the_ties_are_exactly_the_pairs_sides _).2 ⟨k, rfl⟩)
  · exact hm.2 (by cases w <;> simp only [Bool.not_true, Bool.not_false] <;> first | exact ht.1 | exact ht.2)

/-- 9. Option 2's split is the rule's: tiedLinked's members are the rule's members, tiedGridT's ties its ties. -/
theorem option_2s_split_is_the_tie_rules {g : Ctx} (c cm ct : GCtx) (C : ℕ) (d : APFPaper6.TiedGrid.Dn) :
    ((∃ w, IsMemberOf (g := g) w d) ↔ ∃ m : (APFB07Target.tiedLinked c C).Dist, d = Sum.inl m) ∧
      (IsTie (g := g) d ↔ ∃ k : (APFB07Target.tiedGridT cm ct C).Tie, d = Sum.inr k) := by
  refine ⟨⟨?_, ?_⟩, the_ties_are_exactly_the_pairs_sides d⟩
  · rintro ⟨w, hw⟩
    obtain ⟨p, s, rfl⟩ := (the_members_of_a_way_are_exactly_its_sides w d).1 hw
    exact ⟨(w, p, s), rfl⟩
  · rintro ⟨⟨w, p, s⟩, rfl⟩
    exact ⟨w, (the_members_of_a_way_are_exactly_its_sides w _).2 ⟨p, s, rfl⟩⟩

/-- 10. By the tie rule, with option 2's price, BW (a) holds in the world of record for every capacity of at
least 3: the rule's ties are the pair's sides at every context, its members the ways' sides, and the world bound
with those members and with the pair's record as the link meets BW (a). -/
theorem by_the_tie_rule_option_2s_split_is_derived_and_BW_a_holds_on_it (C : ℕ) (hC : 3 ≤ C) :
    (∀ (g : Ctx) (d : APFPaper6.TiedGrid.Dn), IsTie (g := g) d ↔ ∃ k : V3 × Bool, d = Sum.inr k) ∧
      (∀ (g : Ctx) (w : Bool) (d : APFPaper6.TiedGrid.Dn),
        IsMemberOf (g := g) w d ↔ ∃ (p : V3) (s : Bool), d = Sum.inl (w, p, s)) ∧
      APFB07Target.NotEveryEqualSizeTieL (fun g : APFOne.Ctx => APFB07Target.tiedLinked g.1 C) :=
  ⟨fun _ d => the_ties_are_exactly_the_pairs_sides d,
    fun _ w d => the_members_of_a_way_are_exactly_its_sides w d,
    APFB07Target.under_option_2_the_world_of_record_meets_bw_a C hC⟩

end APFOne.TieRule
