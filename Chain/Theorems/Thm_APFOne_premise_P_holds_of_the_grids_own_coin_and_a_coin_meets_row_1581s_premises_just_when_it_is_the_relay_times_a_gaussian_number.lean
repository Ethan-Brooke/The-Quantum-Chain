/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 725; research, record 196)
name: APFOne_premise_P_holds_of_the_grids_own_coin_and_a_coin_meets_row_1581s_premises_just_when_it_is_the_relay_times_a_gaussian_number
title: Premise P holds of the grid's own coin, and a coin meets row 1581's premises just when it is the relay
 times a Gaussian number
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 11:07 Pacific: "yes, i rule it... its also deriveable from the
 definitions". The ruling is record 209: premise P of row 1581 holds, a tick turns nothing (a turn of the world
 done before a tick is the same turn after it). Built on rows 1580 and 1581 and the grid world
 (Def_APFPaper6_MarksOnTheGrid, Def_APFPaper6_MarkAndMaking).
status: PROVED (standard axioms).
statement: in words.
 1. The grid's coin, the relay, adds as numbers add where ways meet.
 2. The relay times a Gaussian number moves one way of a joint and leaves the other as it was.
 3. Premise P holds of the relay times a Gaussian number: it carries the next axis's turn to the present axis's at
    one tick, and the turn of the axis after next to the present axis's at two.
 4. On the grid itself, turning every place's number about the axis a tick moves along and then ticking is ticking
    and then turning every place's number about the present axis.
 5. A coin meets the premises of row 1581 (sums, one way, and P at one tick and at two) just when it is the relay
    times a Gaussian number.
 6. P is not had from the tick's being a fragment alone. The coin that does nothing adds, moves one way and leaves
    the other, and with it a tick still keeps no record and leaves every mark; yet it fails P.
note: What the definitions give. P is derived from the grid world's definitions in this sense: the grid's own coin
 meets it (3), and on the grid the tick goes with turning about the axis it moves along (4). So P is no new
 assumption on the grid world. With P ruled (record 209), 5 says the grid's coin is the one P picks out, up to a
 Gaussian number; at least weight, up to a power of the knock (row 1580). What the definitions do not give: P from
 the tick's being a fragment, keeping no record and leaving every mark (6). And P taken from the relay's
 definition cannot then be used to derive the relay; that would go in a circle. P enters the derivation as the
 author's ruling, and the definitions show the grid meets it. The hand stays a convention and least weight a
 choice. Research row: not an installed count change (record 196). No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Theorems.Thm_APFOne_the_tick_rules_three_readings_derived_a_turn_of_one_way_goes_with_the_knock_sums_add_by_the_ruling_and_a_tick_that_makes_the_next_axis_present_carries_the_turns_along
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.TwoWays

namespace APFOne.TheCoinCharacterized

open APFOne.TickRule APFOne.TickRuleDerived

/-- 1. The grid's coin adds as numbers add where ways meet. -/
theorem the_relay_goes_with_sums (p q : Num4) :
    APFPaper6.MarkWorld.relay (nadd p q) = nadd (APFPaper6.MarkWorld.relay p) (APFPaper6.MarkWorld.relay q) := by
  ext <;> simp [APFPaper6.MarkWorld.relay, nadd] <;> ring

/-- 2. A Gaussian number times the grid's coin moves one way of a joint and leaves the other as it was. -/
theorem the_relay_times_a_number_is_a_turn_of_one_way (c1 c2 : ℤ) :
    ∃ J : Joint2 → Joint2, ∀ a b, J (pairOf a b) =
      pairOf (cmul c1 c2 (APFPaper6.MarkWorld.relay a)) b := by
  refine ⟨actFirst (cmul c1 c2 (APFPaper6.MarkWorld.relay ⟨1, 0, 0, 0⟩))
    (cmul c1 c2 (APFPaper6.MarkWorld.relay ⟨0, 0, 1, 0⟩)), fun a b => ?_⟩
  refine Prod.ext ?_ ?_ <;> ext <;>
    simp only [actFirst, pairOf, cmul, nadd, APFPaper6.MarkWorld.relay] <;> ring

/-- 3. **Premise P holds of the grid's coin.** It carries the next axis's turn to the present axis's at one tick
and the turn of the axis after next to the present axis's at two; so does any Gaussian number times it. -/
theorem premise_P_holds_of_the_relay_times_a_number (c1 c2 : ℤ) (q : Num4) :
    cmul c1 c2 (APFPaper6.MarkWorld.relay (farTurn unitJ q)) =
        farTurn unitI (cmul c1 c2 (APFPaper6.MarkWorld.relay q)) ∧
      cmul c1 c2 (APFPaper6.MarkWorld.relay (cmul c1 c2 (APFPaper6.MarkWorld.relay (farTurn unitK q)))) =
        farTurn unitI (cmul c1 c2 (APFPaper6.MarkWorld.relay (cmul c1 c2 (APFPaper6.MarkWorld.relay q)))) := by
  constructor <;> ext <;>
    simp only [cmul, APFPaper6.MarkWorld.relay, farTurn, qmul, unitI, unitJ, unitK] <;> ring

/-- 4. On the grid itself, turning every place's number about the axis a tick moves along and then ticking is
ticking and then turning every place's number about the present axis. -/
theorem the_grids_tick_goes_with_turning_every_place_about_the_axis_it_moves_along (k : Fin 3)
    (ψ : V3 → Num4) :
    tickField k (fun p => farTurn unitJ (ψ p)) = fun p => farTurn unitI (tickField k ψ p) := by
  funext p
  ext <;> simp only [tickField, APFPaper6.MarkWorld.relay, farTurn, qmul, unitI, unitJ] <;> ring

/-- 5. **The coin characterized.** A coin meets the premises of row 1581 (it adds as numbers add where ways meet,
moves one way of a joint and leaves the other, and, by premise P, carries the next axis's turn to the present
axis's at one tick and the turn of the axis after next to the present axis's at two) just when it is the grid's
coin times a Gaussian number. -/
theorem a_coin_meets_the_premises_just_when_it_is_the_relay_times_a_gaussian_number (f : Num4 → Num4) :
    ((∀ p q, f (nadd p q) = nadd (f p) (f q)) ∧
      (∃ J : Joint2 → Joint2, ∀ a b, J (pairOf a b) = pairOf (f a) b) ∧
      (∀ q, f (farTurn unitJ q) = farTurn unitI (f q)) ∧
      (∀ q, f (f (farTurn unitK q)) = farTurn unitI (f (f q)))) ↔
    ∃ c1 c2 : ℤ, ∀ q, f q = cmul c1 c2 (APFPaper6.MarkWorld.relay q) := by
  constructor
  · rintro ⟨hadd, ⟨J, hJ⟩, hF1, hF2⟩
    have hk := a_turn_of_the_first_way_that_leaves_the_second_as_it_was_goes_with_the_knock f J hJ
    have hf : f = opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) :=
      funext (a_map_that_goes_with_sums_and_the_knock_is_an_operation_on_a_way f hadd hk)
    have h1' : ∀ q, opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) (farTurn unitJ q) =
        farTurn unitI (opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) q) := by
      intro q
      have := hF1 q
      rw [hf] at this
      exact this
    have h2' : ∀ q, opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) (opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩)
        (farTurn unitK q)) = farTurn unitI (opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩)
        (opOn (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) q)) := by
      intro q
      have := hF2 q
      rw [hf] at this
      exact this
    have h3 := two_ticks_that_make_the_axis_after_next_present_carry_its_turn_to_the_next_axiss_at_one
      (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) h1' h2'
    refine ⟨(f ⟨1, 0, 0, 0⟩).r, (f ⟨1, 0, 0, 0⟩).x, fun q => ?_⟩
    have e := a_coin_that_lays_the_number_along_the_next_axis_is_the_relay_times_a_number
      (f ⟨1, 0, 0, 0⟩) (f ⟨0, 0, 1, 0⟩) h1' h3 q
    rw [← hf] at e
    exact e
  · rintro ⟨c1, c2, hc⟩
    have hfc : f = fun q => cmul c1 c2 (APFPaper6.MarkWorld.relay q) := funext hc
    subst hfc
    refine ⟨fun p q => ?_, the_relay_times_a_number_is_a_turn_of_one_way c1 c2,
      fun q => (premise_P_holds_of_the_relay_times_a_number c1 c2 q).1,
      fun q => (premise_P_holds_of_the_relay_times_a_number c1 c2 q).2⟩
    ext <;> simp only [cmul, nadd, APFPaper6.MarkWorld.relay] <;> ring

/-- 6. P is not had from the tick's being a fragment alone: the coin that does nothing adds as numbers add, moves
one way of a joint and leaves the other, and with it a tick still keeps no record and leaves every mark; yet it
does not carry the next axis's turn to the present axis's. -/
theorem the_coin_that_does_nothing_meets_sums_and_one_way_but_not_P :
    (∀ p q : Num4, (fun q => q) (nadd p q) = nadd p q) ∧
      (∃ J : Joint2 → Joint2, ∀ a b, J (pairOf a b) = pairOf ((fun q : Num4 => q) a) b) ∧
      ¬ (∀ q : Num4, (fun q => q) (farTurn unitJ q) = farTurn unitI ((fun q => q) q)) := by
  refine ⟨fun p q => rfl, ⟨id, fun a b => rfl⟩, fun h => ?_⟩
  have := congrArg Num4.y (h ⟨1, 0, 0, 0⟩)
  simp [farTurn, qmul, unitI, unitJ] at this

end APFOne.TheCoinCharacterized
