/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_in_the_variant_with_links_a_turn_keeps_which_makings_of_the_tie_can_run_and_commutes_with_every_making_of_the_tie_while_a_ways_own_side_is_still_seen
title: Call 31. In the variant whose making of the tie reads the pair through the link, a turn of a way keeps which makings of the tie can run, at every place, and commutes with every making of the tie; readings are untouched and no grid distinction sees the turn; a way's own makings at the turn's place are still exchanged; and at the occupant the making of the tie opposed runs before and after a turn
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 05:59 Pacific: "Proceed as advised - tee up calls first" (call
 31 as advised). Def_APFOne_TheVariantWithLinksWhoseMakingOfTheTieReadsThePairThroughTheLink.
 Thm_APFOne_a_turn_is_unseen_by_every_distinction_yet_exchanges_which_makings_can_run_at_its_place_and_every_record_the_grid_keeps_is_at_one_place_so_no_link_runs_between_places
 (pass 229: in the one world a turn exchanges the makings of the tie at its place).
 Thm_APFOne_at_the_tie_one_way_turned_over_is_seen_with_two_links_added_every_turn_keeps_the_pair_read_through_a_link_no_kept_description_fixes_a_way_and_an_odd_loop_closes_a_side
 (pass 227: one way turned over exchanges the pair's sides).
status: Every statement is about the SUPPLIED variant, at the level of what can run and what a fragment
 leaves. Nothing is derived from the inputs. Not shown here: that the declared forms hold in the variant;
 that the turn commutes with a making by the other way or with a tick. A tick moves a way between places,
 and with no link between places it is not expected to commute; that is call 32.
statement: in words.
 1. A making of the pair's mark after a turn of a way equals the turn after the making of the other side.
 2. In the variant, a turn of a way keeps which makings of the tie can run, at every place.
 3. In the variant, a turn of a way and a making of the tie commute, at every place.
 4. A turn leaves the readings as they were: a reading can run after it exactly when before.
 5. No distinction of the grid sees the variant's turn.
 6. A way's own makings at the turn's place are still exchanged: that way's side is still seen.
 7. At the variant's occupant the making of the tie opposed runs and alike does not, before and after a
    turn of the first way at the tie's place.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. A joint record is not claimed to be, or to give, entanglement (ruling record of
 2026-11-17). Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheVariantWithLinksWhoseMakingOfTheTieReadsThePairThroughTheLink
import Theorems.Thm_APFOne_a_turn_is_unseen_by_every_distinction_yet_exchanges_which_makings_can_run_at_its_place_and_every_record_the_grid_keeps_is_at_one_place_so_no_link_runs_between_places

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFOne.Linked

theorem turnFirst_zero : APFOne.TheRing.turnFirst APFPaper6.TwoWaysGrid.zeroJ = APFPaper6.TwoWaysGrid.zeroJ := by
  rw [APFOne.TheRing.turnFirst_eq]; rfl

theorem turnSecond_zero : APFOne.TheRing.turnSecond APFPaper6.TwoWaysGrid.zeroJ = APFPaper6.TwoWaysGrid.zeroJ := by
  rw [APFOne.TheRing.turnSecond_eq]; rfl

/-- 1. A making of the pair's mark after a turn of a way equals the turn after the making of the other
side. -/
theorem gaining_the_pair_after_a_turn_is_the_turn_after_gaining_the_other_side (v : Bool)
    (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWaysGrid.gainPair v (APFOne.TheRing.turnFirst J) =
        APFOne.TheRing.turnFirst (APFPaper6.TwoWaysGrid.gainPair (!v) J) ∧
      APFPaper6.TwoWaysGrid.gainPair v (APFOne.TheRing.turnSecond J) =
        APFOne.TheRing.turnSecond (APFPaper6.TwoWaysGrid.gainPair (!v) J) := by
  rw [APFOne.TheRing.turnFirst_eq, APFOne.TheRing.turnFirst_eq, APFOne.TheRing.turnSecond_eq,
    APFOne.TheRing.turnSecond_eq]
  cases v <;> exact ⟨rfl, rfl⟩

/-- 2. In the variant, a turn of a way keeps which makings of the tie can run, at every place. -/
theorem in_the_variant_a_turn_keeps_which_makings_of_the_tie_can_run (w : Bool) (p : V3)
    (c : APFPaper6.TiedGrid.Ctx) (p' : V3) (u : Bool) (x : SL) :
    runsL (APFPaper6.TiedGrid.Fr.mkPair c p' u) (turnL w p x) ↔
      runsL (APFPaper6.TiedGrid.Fr.mkPair c p' u) x := by
  show APFPaper6.TwoWaysGrid.pairOpen (xor u ((turnL w p x).2 c p')) ((turnL w p x).1.2 p' p') ↔
    APFPaper6.TwoWaysGrid.pairOpen (xor u (x.2 c p')) (x.1.2 p' p')
  by_cases hp : p' = p
  · subst hp
    have hx : xor u (!x.2 c p') = !(xor u (x.2 c p')) := by cases u <;> cases x.2 c p' <;> rfl
    cases w
    · simp only [turnL, turnField, if_true, ite_true, Bool.false_eq_true, if_false, ↓reduceIte, hx]
      rw [(APFOne.TheRing.turning_one_way_over_exchanges_the_sides_of_the_pair _ _).2, Bool.not_not]
    · simp only [turnL, turnField, if_true, ite_true, ↓reduceIte, hx]
      rw [(APFOne.TheRing.turning_one_way_over_exchanges_the_sides_of_the_pair _ _).1, Bool.not_not]
  · cases w <;> simp [turnL, turnField, hp]

/-- 3. In the variant, a turn of a way and a making of the tie commute, at every place. -/
theorem in_the_variant_a_turn_and_a_making_of_the_tie_commute (w : Bool) (p : V3)
    (c : APFPaper6.TiedGrid.Ctx) (p' : V3) (u : Bool) (x : SL) :
    actL (APFPaper6.TiedGrid.Fr.mkPair c p' u) (turnL w p x) =
      turnL w p (actL (APFPaper6.TiedGrid.Fr.mkPair c p' u) x) := by
  have g := gaining_the_pair_after_a_turn_is_the_turn_after_gaining_the_other_side
  have hx : ∀ l : Bool, xor u (!l) = !(xor u l) := fun l => by cases u <;> cases l <;> rfl
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext a b
  show APFPaper6.TwoWaysGrid.madePairF p' (xor u ((turnL w p x).2 c p')) (turnField w p x.1.2) a b =
    turnField w p (APFPaper6.TwoWaysGrid.madePairF p' (xor u (x.2 c p')) x.1.2) a b
  simp only [APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, turnField, turnL]
  by_cases hp : p' = p
  · subst hp
    cases w <;> by_cases ha : a = p' <;> by_cases hb : b = p' <;>
      simp [ha, hb, hx, (g _ _).1, (g _ _).2, turnFirst_zero, turnSecond_zero]
  · cases w <;> by_cases ha : a = p' <;> by_cases hb : b = p' <;> by_cases ha' : a = p <;>
      by_cases hb' : b = p <;> simp_all [turnFirst_zero, turnSecond_zero]

/-- 4. A turn leaves the readings as they were. -/
theorem in_the_variant_a_turn_leaves_the_readings (w : Bool) (p : V3) (c : APFPaper6.TiedGrid.Ctx)
    (w' : Bool) (p' : V3) (s : Bool) (x : SL) :
    (runsL (APFPaper6.TiedGrid.Fr.rd c w' p' s) (turnL w p x) ↔
        runsL (APFPaper6.TiedGrid.Fr.rd c w' p' s) x) ∧
      (runsL (APFPaper6.TiedGrid.Fr.rdPair c p' s) (turnL w p x) ↔
        runsL (APFPaper6.TiedGrid.Fr.rdPair c p' s) x) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- 5. No distinction of the grid sees the variant's turn. -/
theorem no_grid_distinction_sees_the_variants_turn (w : Bool) (p : V3) (g : APFPaper6.TiedGrid.Ctx)
    (d : APFPaper6.TiedGrid.Dn) (x : SL) :
    APFPaper6.TiedGrid.readSide g d (turnL w p x).1 = APFPaper6.TiedGrid.readSide g d x.1 := by
  cases d <;> rfl

/-- 6. A way's own makings at the turn's place are still exchanged. -/
theorem in_the_variant_a_ways_own_makings_at_the_turns_place_are_still_exchanged (p : V3)
    (c : APFPaper6.TiedGrid.Ctx) (s : Bool) (x : SL) :
    (runsL (APFPaper6.TiedGrid.Fr.mk c true p s) (turnL true p x) ↔
        runsL (APFPaper6.TiedGrid.Fr.mk c true p (!s)) x) ∧
      (runsL (APFPaper6.TiedGrid.Fr.mk c false p s) (turnL false p x) ↔
        runsL (APFPaper6.TiedGrid.Fr.mk c false p (!s)) x) := by
  constructor
  · show APFPaper6.TwoWaysGrid.openFirstAt p s (turnField true p x.1.2) ↔
      APFPaper6.TwoWaysGrid.openFirstAt p (!s) x.1.2
    rw [show turnField true p x.1.2 = fun a b => if a = p then APFOne.TheRing.turnFirst (x.1.2 a b)
      else x.1.2 a b from rfl, APFOne.TheLink.open_first_after_turning_the_first_way, if_pos rfl]
  · show APFPaper6.TwoWaysGrid.openSecondAt p s (turnField false p x.1.2) ↔
      APFPaper6.TwoWaysGrid.openSecondAt p (!s) x.1.2
    rw [show turnField false p x.1.2 = fun a b => if b = p then APFOne.TheRing.turnSecond (x.1.2 a b)
      else x.1.2 a b from rfl, APFOne.TheLink.open_second_after_turning_the_second_way, if_pos rfl]

/-- 7. At the variant's occupant the making of the tie opposed runs and alike does not, before and after
a turn of the first way at the tie's place. -/
theorem at_the_variants_occupant_the_making_of_the_tie_opposed_runs_before_and_after_a_turn (p0 : V3)
    (c : APFPaper6.TiedGrid.Ctx) :
    (runsL (APFPaper6.TiedGrid.Fr.mkPair c p0 false) (occL p0) ∧
        ¬ runsL (APFPaper6.TiedGrid.Fr.mkPair c p0 true) (occL p0)) ∧
      (runsL (APFPaper6.TiedGrid.Fr.mkPair c p0 false) (turnL true p0 (occL p0)) ∧
        ¬ runsL (APFPaper6.TiedGrid.Fr.mkPair c p0 true) (turnL true p0 (occL p0))) := by
  obtain ⟨h1, h2, -, -⟩ :=
    APFOne.ByTheTie.at_the_tie_only_the_side_opposed_can_be_gained_and_each_way_can_gain_either_side
  have hj : (occL p0).1.2 p0 p0 = APFPaper6.TwoWays.singlet := by
    show APFPaper6.TwoWaysGrid.onlyAtJ p0 p0 APFPaper6.TwoWays.singlet p0 p0 = _
    simp [APFPaper6.TwoWaysGrid.onlyAtJ]
  have before : ∀ u, runsL (APFPaper6.TiedGrid.Fr.mkPair c p0 u) (occL p0) ↔
      APFPaper6.TwoWaysGrid.pairOpen u APFPaper6.TwoWays.singlet := fun u => by
    show APFPaper6.TwoWaysGrid.pairOpen (xor u false) ((occL p0).1.2 p0 p0) ↔ _
    rw [hj, Bool.xor_false]
  have after := fun u => (in_the_variant_a_turn_keeps_which_makings_of_the_tie_can_run true p0 c p0 u
    (occL p0)).trans (before u)
  exact ⟨⟨(before false).2 h2, fun h => h1 ((before true).1 h)⟩,
    ⟨(after false).2 h2, fun h => h1 ((after true).1 h)⟩⟩

end APFOne.Linked
