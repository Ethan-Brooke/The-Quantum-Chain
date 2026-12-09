/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_in_the_quarter_turn_one_world_a_way_turned_place_by_place_with_its_links_carries_every_word_at_even_links_it_is_the_one_world_and_the_sign_is_its_even_case
title: Call 33 as amended. In the quarter-turn one world, a way turned at each place by any count of quarter turns, with its links turned to match, carries every word, ticks and the coupled step included; at links of count nought it is the one world; and the sign variant is its case of links of count nought or two, the sign at a place being two quarter turns there
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 07:48 Pacific: "Yes". The note from Sib of 07:40 and Sib's
 Thm_APFSib_the_grids_tick_read_through_quarter_turn_links_carries_a_quarter_turn_made_place_by_place_and_no_tick_through_links_carries_a_side_exchange
 (carried byte for byte), whose fragment-level results are used here as they stand. Passes 235 and 236.
status: Every statement is about the SUPPLIED quarter-turn one world. Nothing is derived from the inputs.
statement: in words.
 1. Each way turned place by place is the joint turned at each pair of places, so it keeps where every side
    can be gained and commutes with every making, each way's and the pair's.
 2. The one world's turn in place commutes with a way turned place by place.
 3. Every fragment of the variant runs after a turn exactly when it ran before, and leaves the turn of what it
    left: each way's tick carries its own way's turn through its turned links and the other way's turn with
    no change of links.
 4. In the quarter-turn one world the same holds of every fragment, the marks' and the coupled step included;
    so every word runs after a turn as before, and what can follow is unchanged at any capacity.
 5. At links of count nought the quarter-turn one world runs as the one world, and what can follow is the one
    world's; so after any list of turns from there it is the one world's, at the occupant among them.
 6. The sign variant is the case of links of count nought or two: each tick through such links is the sign
    variant's tick, so a word runs as in the signed one world and what can follow is the same.
 7. The sign at a place, with the links there flipped, is two quarter turns at that place with the links
    turned to match.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheQuarterTurnOneWorldAWaysNumberTurnedPlaceByPlaceAndTicksThatReadQuarterTurnLinks
import Theorems.Thm_APFSib_the_grids_tick_read_through_quarter_turn_links_carries_a_quarter_turn_made_place_by_place_and_no_tick_through_links_carries_a_side_exchange
import Theorems.Thm_APFOne_the_signed_one_world_carries_every_word_by_a_sign_at_a_place_and_at_even_links_it_is_the_one_world_at_the_occupant_among_them

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper1.Continuation

namespace APFOne.Quarter

/-- 1. Each way turned place by place is the joint turned at each pair of places. -/
theorem turnWay_true (g : V3 → ZMod 4) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    turnWay true g Ψ = APFSib.Links.turnJointAt (fun p _ => g p) Ψ :=
  (APFSib.Links.each_way_turned_place_by_place_is_the_joint_turned_at_each_pair_of_places g Ψ).1

theorem turnWay_false (g : V3 → ZMod 4) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    turnWay false g Ψ = APFSib.Links.turnJointAt (fun _ q => g q) Ψ :=
  (APFSib.Links.each_way_turned_place_by_place_is_the_joint_turned_at_each_pair_of_places g Ψ).2

theorem open_after_a_turn (w : Bool) (g : V3 → ZMod 4) (w' : Bool) (p : V3) (s : Bool)
    (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.openAt w' p s (turnWay w g Ψ) ↔ APFPaper6.TwoWaysGrid.openAt w' p s Ψ := by
  have key : ∀ n, APFPaper6.TwoWaysGrid.openAt w' p s (APFSib.Links.turnJointAt n Ψ) ↔
      APFPaper6.TwoWaysGrid.openAt w' p s Ψ := fun n => by
    cases w'
    · exact (APFSib.Links.a_turn_at_each_pair_of_places_keeps_where_each_side_can_be_gained n Ψ p s).2.1
    · exact (APFSib.Links.a_turn_at_each_pair_of_places_keeps_where_each_side_can_be_gained n Ψ p s).1
  cases w
  · rw [turnWay_false]; exact key _
  · rw [turnWay_true]; exact key _

theorem the_pair_open_after_a_turn (w : Bool) (g : V3 → ZMod 4) (p : V3) (u : Bool)
    (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.openPairAt p u (turnWay w g Ψ) ↔ APFPaper6.TwoWaysGrid.openPairAt p u Ψ := by
  cases w
  · rw [turnWay_false]
    exact (APFSib.Links.a_turn_at_each_pair_of_places_keeps_where_each_side_can_be_gained _ Ψ p u).2.2
  · rw [turnWay_true]
    exact (APFSib.Links.a_turn_at_each_pair_of_places_keeps_where_each_side_can_be_gained _ Ψ p u).2.2

theorem a_making_after_a_turn (w : Bool) (g : V3 → ZMod 4) (w' : Bool) (p : V3) (s : Bool)
    (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.madeF w' p s (turnWay w g Ψ) = turnWay w g (APFPaper6.TwoWaysGrid.madeF w' p s Ψ) := by
  cases w <;> cases w' <;> simp only [turnWay_false, turnWay_true, APFPaper6.TwoWaysGrid.madeF]
  · exact (APFSib.Links.every_making_commutes_with_a_turn_at_each_pair_of_places _ Ψ p s).2.1
  · exact (APFSib.Links.every_making_commutes_with_a_turn_at_each_pair_of_places _ Ψ p s).1
  · exact (APFSib.Links.every_making_commutes_with_a_turn_at_each_pair_of_places _ Ψ p s).2.1
  · exact (APFSib.Links.every_making_commutes_with_a_turn_at_each_pair_of_places _ Ψ p s).1

theorem the_ties_making_after_a_turn (w : Bool) (g : V3 → ZMod 4) (p : V3) (u : Bool)
    (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.madePairF p u (turnWay w g Ψ) = turnWay w g (APFPaper6.TwoWaysGrid.madePairF p u Ψ) := by
  cases w <;> simp only [turnWay_false, turnWay_true]
  · exact (APFSib.Links.every_making_commutes_with_a_turn_at_each_pair_of_places _ Ψ p u).2.2
  · exact (APFSib.Links.every_making_commutes_with_a_turn_at_each_pair_of_places _ Ψ p u).2.2

/-- 2. The one world's turn in place commutes with a way turned place by place. -/
theorem iPow_iTurn (n : ZMod 4) (q : Num4) :
    APFSib.Links.iPow n (APFSib.Links.iTurn q) = APFSib.Links.iTurn (APFSib.Links.iPow n q) := by
  show APFSib.Links.iTurn^[n.val] (APFSib.Links.iTurn q) = APFSib.Links.iTurn (APFSib.Links.iTurn^[n.val] q)
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']

theorem the_one_worlds_turn_commutes_with_a_way_turned_place_by_place (w : Bool) (g : V3 → ZMod 4)
    (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFOne.turnField (turnWay w g Ψ) = turnWay w g (APFOne.turnField Ψ) := by
  have hi : ∀ q : Num4, turnInPlace APFOne.uTurn q = APFSib.Links.iTurn q := fun q =>
    ((APFSib.Links.the_turn_by_the_one_worlds_unit_is_the_common_quarter_turn q).1).symm
  have key : ∀ n : V3 → V3 → ZMod 4, APFOne.turnField (APFSib.Links.turnJointAt n Ψ) =
      APFSib.Links.turnJointAt n (APFOne.turnField Ψ) := by
    intro n; funext p q
    simp only [APFOne.turnField, APFOne.turnJ, APFSib.Links.turnJointAt, APFSib.Links.jointPow, hi, iPow_iTurn]
  cases w
  · rw [turnWay_false, turnWay_false]; exact key _
  · rw [turnWay_true, turnWay_true]; exact key _

/-- 3. Every fragment of the variant runs after a turn exactly when it ran before. -/
theorem a_fragment_runs_after_a_turn_exactly_when_it_ran (w : Bool) (g : V3 → ZMod 4)
    {a b : APFPaper6.TiedGrid.Ctx} (f : APFPaper6.TiedGrid.Fr a b) (x : SQ) :
    runsQ f (gaugeQ w g x) ↔ runsQ f x := by
  cases f with
  | rd w' p s => exact Iff.rfl
  | rdPair p u => exact Iff.rfl
  | mk w' p s => exact open_after_a_turn w g w' p s x.1.2
  | mkPair p u => exact the_pair_open_after_a_turn w g p u x.1.2
  | tick1 => exact Iff.rfl
  | tick2 => exact Iff.rfl

/-- Every fragment of the variant after a turn leaves the turn of what it left. -/
theorem a_fragment_after_a_turn_leaves_the_turn_of_what_it_left (w : Bool) (g : V3 → ZMod 4)
    {a b : APFPaper6.TiedGrid.Ctx} (f : APFPaper6.TiedGrid.Fr a b) (x : SQ) :
    actQ f (gaugeQ w g x) = gaugeQ w g (actQ f x) := by
  cases f with
  | rd w' p s => rfl
  | rdPair p u => rfl
  | mk w' p s =>
    refine Prod.ext (Prod.ext rfl ?_) rfl
    exact a_making_after_a_turn w g w' p s x.1.2
  | mkPair p u =>
    refine Prod.ext (Prod.ext rfl ?_) rfl
    exact the_ties_making_after_a_turn w g p u x.1.2
  | tick1 =>
    refine Prod.ext (Prod.ext rfl ?_) rfl
    cases w
    · exact (APFSib.Links.each_ways_tick_commutes_with_the_other_way_turned_place_by_place (a.1 + 1) g
        (x.2.1 (a.1 + 1)) x.1.2).1
    · exact APFSib.Links.the_first_ways_tick_through_turned_links_carries_its_quarter_turn_made_place_by_place
        (a.1 + 1) g (x.2.1 (a.1 + 1)) x.1.2
  | tick2 =>
    refine Prod.ext (Prod.ext rfl ?_) rfl
    cases w
    · exact APFSib.Links.the_second_ways_tick_through_turned_links_carries_its_quarter_turn_made_place_by_place
        (a.2 + 1) g (x.2.2 (a.2 + 1)) x.1.2
    · exact (APFSib.Links.each_ways_tick_commutes_with_the_other_way_turned_place_by_place (a.2 + 1) g
        (x.2.2 (a.2 + 1)) x.1.2).2

/-- 4. In the quarter-turn one world, every fragment runs after a turn exactly when it ran before. -/
theorem a_fragment_of_the_quarter_turn_one_world_runs_after_a_turn_exactly_when_it_ran (w : Bool)
    (g : V3 → ZMod 4) {c d : APFOne.Ctx} (f : APFOne.Fr c d) (x : StQ c) :
    runsQO f (gaugeQO w g x) ↔ runsQO f x := by
  cases f with
  | grid b f => exact a_fragment_runs_after_a_turn_exactly_when_it_ran w g f x.1
  | marks a f => exact Iff.rfl
  | knockBoth a => exact Iff.rfl

theorem a_fragment_of_the_quarter_turn_one_world_after_a_turn_leaves_the_turn_of_what_it_left (w : Bool)
    (g : V3 → ZMod 4) {c d : APFOne.Ctx} (f : APFOne.Fr c d) (x : StQ c) :
    actQO f (gaugeQO w g x) = gaugeQO w g (actQO f x) := by
  cases f with
  | grid b f =>
    exact congrArg (fun y => (y, x.2)) (a_fragment_after_a_turn_leaves_the_turn_of_what_it_left w g f x.1)
  | marks a f => rfl
  | knockBoth a =>
    refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl
    exact the_one_worlds_turn_commutes_with_a_way_turned_place_by_place w g x.1.1.2

theorem a_word_of_the_quarter_turn_one_world_runs_after_a_turn_exactly_as_it_ran (w : Bool) (g : V3 → ZMod 4)
    {c d : APFOne.Ctx} (ws : Word APFOne.Fr c d) (x : StQ c) (z : StQ d) :
    Executes stepQO ws (gaugeQO w g x) z ↔ ∃ y, z = gaugeQO w g y ∧ Executes stepQO ws x y := by
  induction ws with
  | nil =>
    constructor
    · intro hz; exact ⟨x, hz.symm, rfl⟩
    · rintro ⟨y, rfl, rfl⟩; rfl
  | cons f ws ih =>
    constructor
    · rintro ⟨y, ⟨h1, rfl⟩, h2⟩
      rw [a_fragment_of_the_quarter_turn_one_world_after_a_turn_leaves_the_turn_of_what_it_left w g f x] at h2
      obtain ⟨y', rfl, h3⟩ := (ih _ _).1 h2
      exact ⟨y', rfl, _,
        ⟨(a_fragment_of_the_quarter_turn_one_world_runs_after_a_turn_exactly_when_it_ran w g f x).1 h1, rfl⟩, h3⟩
    · rintro ⟨y, rfl, y', ⟨h1, rfl⟩, h3⟩
      refine ⟨_, ⟨(a_fragment_of_the_quarter_turn_one_world_runs_after_a_turn_exactly_when_it_ran w g f x).2 h1,
        rfl⟩, ?_⟩
      rw [a_fragment_of_the_quarter_turn_one_world_after_a_turn_leaves_the_turn_of_what_it_left w g f x]
      exact (ih _ _).2 ⟨y, rfl, h3⟩

theorem what_can_follow_in_the_quarter_turn_one_world_is_unchanged_by_a_turn (C : NNReal) (w : Bool)
    (g : V3 → ZMod 4) (c : APFOne.Ctx) (x : StQ c) (W : WordFrom APFOne.Fr c) :
    InClassQO C c (gaugeQO w g x) W ↔ InClassQO C c x W := by
  unfold InClassQO Cont
  constructor
  · rintro ⟨⟨z, hz⟩, hb⟩
    obtain ⟨y, -, hy⟩ := (a_word_of_the_quarter_turn_one_world_runs_after_a_turn_exactly_as_it_ran w g W.2 x z).1 hz
    exact ⟨⟨y, hy⟩, hb⟩
  · rintro ⟨⟨y, hy⟩, hb⟩
    exact ⟨⟨gaugeQO w g y,
      (a_word_of_the_quarter_turn_one_world_runs_after_a_turn_exactly_as_it_ran w g W.2 x _).2 ⟨y, rfl, hy⟩⟩, hb⟩

/-- 5. At links of count nought the quarter-turn one world runs as the one world. -/
theorem at_even_links_a_fragment_of_the_quarter_turn_one_world_runs_and_leaves_as_in_the_one_world
    {c d : APFOne.Ctx} (f : APFOne.Fr c d) (x : APFOne.St c) :
    (runsQO f (evenQO x) ↔ APFOne.runs f x) ∧ actQO f (evenQO x) = evenQO (APFOne.act f x) := by
  cases f with
  | grid b f =>
    refine ⟨Iff.rfl, ?_⟩
    cases f with
    | tick1 =>
      refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl
      exact (APFSib.Links.at_even_links_each_ways_tick_through_links_is_its_tick _ _).2
    | tick2 =>
      refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl
      exact (APFSib.Links.at_even_links_each_ways_tick_through_links_is_its_tick _ _).1
    | rd => rfl
    | rdPair => rfl
    | mk => rfl
    | mkPair => rfl
  | marks a f => exact ⟨Iff.rfl, rfl⟩
  | knockBoth a => exact ⟨Iff.rfl, rfl⟩

theorem at_even_links_a_word_of_the_quarter_turn_one_world_runs_as_in_the_one_world {c d : APFOne.Ctx}
    (ws : Word APFOne.Fr c d) (x : APFOne.St c) (z : StQ d) :
    Executes stepQO ws (evenQO x) z ↔ ∃ y, z = evenQO y ∧ Executes APFOne.step ws x y := by
  induction ws with
  | nil =>
    constructor
    · intro hz; exact ⟨x, hz.symm, rfl⟩
    · rintro ⟨y, rfl, rfl⟩; rfl
  | cons f ws ih =>
    obtain ⟨hr, ha⟩ :=
      at_even_links_a_fragment_of_the_quarter_turn_one_world_runs_and_leaves_as_in_the_one_world f x
    constructor
    · rintro ⟨y, ⟨h1, rfl⟩, h2⟩
      rw [ha] at h2
      obtain ⟨y', rfl, h3⟩ := (ih _ _).1 h2
      exact ⟨y', rfl, _, ⟨hr.1 h1, rfl⟩, h3⟩
    · rintro ⟨y, rfl, y', ⟨h1, rfl⟩, h3⟩
      refine ⟨_, ⟨hr.2 h1, rfl⟩, ?_⟩
      rw [ha]
      exact (ih _ _).2 ⟨y, rfl, h3⟩

theorem at_even_links_what_can_follow_in_the_quarter_turn_one_world_is_the_one_worlds (C : NNReal)
    (c : APFOne.Ctx) (x : APFOne.St c) (W : WordFrom APFOne.Fr c) :
    InClassQO C c (evenQO x) W ↔ APFOne.InClass C c x W := by
  unfold InClassQO APFOne.InClass Cont
  constructor
  · rintro ⟨⟨z, hz⟩, hb⟩
    obtain ⟨y, -, hy⟩ := (at_even_links_a_word_of_the_quarter_turn_one_world_runs_as_in_the_one_world W.2 x z).1 hz
    exact ⟨⟨y, hy⟩, hb⟩
  · rintro ⟨⟨y, hy⟩, hb⟩
    exact ⟨⟨evenQO y,
      (at_even_links_a_word_of_the_quarter_turn_one_world_runs_as_in_the_one_world W.2 x _).2 ⟨y, rfl, hy⟩⟩, hb⟩

theorem after_any_turns_from_even_links_what_can_follow_is_the_one_worlds (C : NNReal) (c : APFOne.Ctx)
    (x : APFOne.St c) (turns : List (Bool × (V3 → ZMod 4))) (W : WordFrom APFOne.Fr c) :
    InClassQO C c (turns.foldr (fun wg y => gaugeQO wg.1 wg.2 y) (evenQO x)) W ↔ APFOne.InClass C c x W := by
  induction turns with
  | nil => exact at_even_links_what_can_follow_in_the_quarter_turn_one_world_is_the_one_worlds C c x W
  | cons wg turns ih =>
    rw [List.foldr_cons, what_can_follow_in_the_quarter_turn_one_world_is_unchanged_by_a_turn]
    exact ih

theorem after_any_turns_at_the_occupant_what_can_follow_is_the_one_worlds (C : NNReal) (p0 : V3)
    (c : APFOne.Ctx) (turns : List (Bool × (V3 → ZMod 4))) (W : WordFrom APFOne.Fr c) :
    InClassQO C c (turns.foldr (fun wg y => gaugeQO wg.1 wg.2 y) (evenQO (APFOne.occAt p0 c))) W ↔
      APFOne.InClass C c (APFOne.occAt p0 c) W :=
  after_any_turns_from_even_links_what_can_follow_is_the_one_worlds C c _ turns W

/-- 6. The sign variant is the case of links of count nought or two. -/
theorem iPow_of_a_sign (b : Bool) (q : Num4) :
    APFSib.Links.iPow (if b then 2 else 0) q = APFOne.Signed.sg b q := by
  cases b
  · exact APFSib.Links.iPow_zero q
  · exact APFSib.Links.two_quarter_turns_are_the_sign q

theorem neg_of_a_sign (b : Bool) : (-(if b then (2 : ZMod 4) else 0)) = if b then 2 else 0 := by
  cases b <;> decide

theorem relay_sg (b : Bool) (q : Num4) :
    APFPaper6.MarkWorld.relay (APFOne.Signed.sg b q) = APFOne.Signed.sg b (APFPaper6.MarkWorld.relay q) := by
  cases b
  · rfl
  · exact APFOne.Signed.relay_negN q

theorem the_tick_through_links_of_count_nought_or_two_is_the_signed_rule (k : Fin 3) (l : V3 → Bool)
    (ψ : V3 → Num4) :
    APFSib.Links.tickThrough k (fun p => if l p then 2 else 0) ψ = APFOne.Signed.tickFieldS k l ψ := by
  funext p
  simp only [APFSib.Links.tickThrough, APFOne.Signed.tickFieldS, APFOne.Signed.assemble, APFSib.Links.trueFrom,
    neg_of_a_sign, iPow_of_a_sign, relay_sg]

theorem the_first_ways_tick_through_links_of_count_nought_or_two_is_the_sign_variants (k : Fin 3)
    (L : APFOne.Signed.Links) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFSib.Links.tickFirstThrough k (ofSign L k) Ψ = APFOne.Signed.tickFirstS k L Ψ := by
  funext a q
  have e : ofSign L k = fun p => if L k p then 2 else 0 := rfl
  unfold APFSib.Links.tickFirstThrough APFOne.Signed.tickFirstS
  rw [e, the_tick_through_links_of_count_nought_or_two_is_the_signed_rule,
    the_tick_through_links_of_count_nought_or_two_is_the_signed_rule]

theorem the_second_ways_tick_through_links_of_count_nought_or_two_is_the_sign_variants (k : Fin 3)
    (L : APFOne.Signed.Links) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFSib.Links.tickSecondThrough k (ofSign L k) Ψ = APFOne.Signed.tickSecondS k L Ψ := by
  funext a q
  have e : ofSign L k = fun p => if L k p then 2 else 0 := rfl
  unfold APFSib.Links.tickSecondThrough APFOne.Signed.tickSecondS
  rw [e, the_tick_through_links_of_count_nought_or_two_is_the_signed_rule,
    the_tick_through_links_of_count_nought_or_two_is_the_signed_rule]

theorem at_links_of_count_nought_or_two_a_fragment_runs_and_leaves_as_in_the_sign_variant
    {a b : APFPaper6.TiedGrid.Ctx} (f : APFPaper6.TiedGrid.Fr a b) (x : APFOne.Signed.SS) :
    (runsQ f (embS x) ↔ APFOne.Signed.runsS f x) ∧ actQ f (embS x) = embS (APFOne.Signed.actS f x) := by
  refine ⟨Iff.rfl, ?_⟩
  cases f with
  | tick1 =>
    refine Prod.ext (Prod.ext rfl ?_) rfl
    exact the_first_ways_tick_through_links_of_count_nought_or_two_is_the_sign_variants _ _ _
  | tick2 =>
    refine Prod.ext (Prod.ext rfl ?_) rfl
    exact the_second_ways_tick_through_links_of_count_nought_or_two_is_the_sign_variants _ _ _
  | rd => rfl
  | rdPair => rfl
  | mk => rfl
  | mkPair => rfl

theorem at_links_of_count_nought_or_two_a_fragment_of_the_quarter_turn_one_world_runs_as_in_the_signed
    {c d : APFOne.Ctx} (f : APFOne.Fr c d) (x : APFOne.Signed.StO c) :
    (runsQO f (embSO x) ↔ APFOne.Signed.runsO f x) ∧ actQO f (embSO x) = embSO (APFOne.Signed.actO f x) := by
  cases f with
  | grid b f =>
    obtain ⟨h1, h2⟩ := at_links_of_count_nought_or_two_a_fragment_runs_and_leaves_as_in_the_sign_variant f x.1
    exact ⟨h1, congrArg (fun y => (y, x.2)) h2⟩
  | marks a f => exact ⟨Iff.rfl, rfl⟩
  | knockBoth a => exact ⟨Iff.rfl, rfl⟩

theorem at_links_of_count_nought_or_two_a_word_runs_as_in_the_signed_one_world {c d : APFOne.Ctx}
    (ws : Word APFOne.Fr c d) (x : APFOne.Signed.StO c) (z : StQ d) :
    Executes stepQO ws (embSO x) z ↔ ∃ y, z = embSO y ∧ Executes APFOne.Signed.stepO ws x y := by
  induction ws with
  | nil =>
    constructor
    · intro hz; exact ⟨x, hz.symm, rfl⟩
    · rintro ⟨y, rfl, rfl⟩; rfl
  | cons f ws ih =>
    obtain ⟨hr, ha⟩ :=
      at_links_of_count_nought_or_two_a_fragment_of_the_quarter_turn_one_world_runs_as_in_the_signed f x
    constructor
    · rintro ⟨y, ⟨h1, rfl⟩, h2⟩
      rw [ha] at h2
      obtain ⟨y', rfl, h3⟩ := (ih _ _).1 h2
      exact ⟨y', rfl, _, ⟨hr.1 h1, rfl⟩, h3⟩
    · rintro ⟨y, rfl, y', ⟨h1, rfl⟩, h3⟩
      refine ⟨_, ⟨hr.2 h1, rfl⟩, ?_⟩
      rw [ha]
      exact (ih _ _).2 ⟨y, rfl, h3⟩

theorem at_links_of_count_nought_or_two_what_can_follow_is_the_signed_one_worlds (C : NNReal) (c : APFOne.Ctx)
    (x : APFOne.Signed.StO c) (W : WordFrom APFOne.Fr c) :
    InClassQO C c (embSO x) W ↔ APFOne.Signed.InClassO C c x W := by
  unfold InClassQO APFOne.Signed.InClassO Cont
  constructor
  · rintro ⟨⟨z, hz⟩, hb⟩
    obtain ⟨y, -, hy⟩ := (at_links_of_count_nought_or_two_a_word_runs_as_in_the_signed_one_world W.2 x z).1 hz
    exact ⟨⟨y, hy⟩, hb⟩
  · rintro ⟨⟨y, hy⟩, hb⟩
    exact ⟨⟨embSO y,
      (at_links_of_count_nought_or_two_a_word_runs_as_in_the_signed_one_world W.2 x _).2 ⟨y, rfl, hy⟩⟩, hb⟩

/-- 7. The sign at a place, with the links there flipped, is two quarter turns there with the links turned
to match. -/
theorem iPow_if (P : Prop) [Decidable P] (q : Num4) :
    APFSib.Links.iPow (if P then 2 else 0) q = if P then APFOne.Signed.negN q else q := by
  split_ifs
  · exact APFSib.Links.two_quarter_turns_are_the_sign q
  · exact APFSib.Links.iPow_zero q

theorem the_sign_is_two_quarter_turns (w : Bool) (p : V3) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFOne.Signed.signField w p Ψ = turnWay w (fun q => if q = p then 2 else 0) Ψ := by
  funext a b
  cases w
  · show (if b = p then APFOne.Signed.negJ (Ψ a b) else Ψ a b) =
      (APFSib.Links.iPow (if b = p then 2 else 0) (Ψ a b).1, APFSib.Links.iPow (if b = p then 2 else 0) (Ψ a b).2)
    rw [iPow_if, iPow_if]
    split_ifs <;> rfl
  · show (if a = p then APFOne.Signed.negJ (Ψ a b) else Ψ a b) =
      APFPaper6.TwoWaysGrid.swapJ (APFSib.Links.iPow (if a = p then 2 else 0) (APFPaper6.TwoWaysGrid.swapJ (Ψ a b)).1,
        APFSib.Links.iPow (if a = p then 2 else 0) (APFPaper6.TwoWaysGrid.swapJ (Ψ a b)).2)
    rw [iPow_if, iPow_if]
    split_ifs
    · rw [APFOne.Signed.swapJ_negN_pair, APFSib.Links.swapJ_swapJ]
    · exact (APFSib.Links.swapJ_swapJ (Ψ a b)).symm

theorem the_flipped_links_are_the_links_turned_by_two_at_the_place (p : V3) (L : APFOne.Signed.Links) :
    ofSign (APFOne.Signed.flipAround p L) = turnLinksAll (fun q => if q = p then 2 else 0) (ofSign L) := by
  funext k q
  simp only [ofSign, APFOne.Signed.flipAround, APFOne.Signed.flip1, turnLinksAll, APFSib.Links.turnLinks]
  by_cases hq : q = p
  · subst hq
    have h1 : ¬ APFPaper6.MarkGrid.ahead k q = q := APFSib.Links.ahead_ne k q
    simp only [eq_self_iff_true, true_or, if_true, h1, if_false]
    generalize L k q = b
    cases b <;> decide
  · by_cases hb : q = APFPaper6.MarkGrid.behind k p
    · subst hb
      have h1 : APFPaper6.MarkGrid.ahead k (APFPaper6.MarkGrid.behind k p) = p := APFSib.Links.ahead_behind k p
      simp only [hq, eq_self_iff_true, or_true, if_true, h1, if_false]
      generalize L k (APFPaper6.MarkGrid.behind k p) = b
      cases b <;> decide
    · have h1 : ¬ APFPaper6.MarkGrid.ahead k q = p := fun h =>
        hb (by rw [← h, APFPaper6.MarkGrid.the_place_behind_the_place_ahead])
      simp only [hq, hb, or_self, if_false, h1, add_zero, sub_zero]

theorem the_sign_at_a_place_is_two_quarter_turns_there (w : Bool) (p : V3) (x : APFOne.Signed.SS) :
    embS (APFOne.Signed.gaugeS w p x) = gaugeQ w (fun q => if q = p then 2 else 0) (embS x) := by
  refine Prod.ext (Prod.ext rfl (the_sign_is_two_quarter_turns w p x.1.2)) ?_
  cases w
  · exact Prod.ext rfl (the_flipped_links_are_the_links_turned_by_two_at_the_place p x.2.2)
  · exact Prod.ext (the_flipped_links_are_the_links_turned_by_two_at_the_place p x.2.1) rfl

theorem in_the_quarter_turn_one_world_the_sign_at_a_place_is_two_quarter_turns_there (w : Bool) (p : V3)
    {c : APFOne.Ctx} (x : APFOne.Signed.StO c) :
    embSO (APFOne.Signed.gaugeO w p x) = gaugeQO w (fun q => if q = p then 2 else 0) (embSO x) :=
  congrArg (fun y => (y, x.2)) (the_sign_at_a_place_is_two_quarter_turns_there w p x.1)

end APFOne.Quarter
