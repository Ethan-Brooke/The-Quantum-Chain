/-
name: APFSEO_Another_rule_of_the_present_state_makes_the_same_quarter_turn_in_seven_steps_crossing_the_drive_twice_more_on_the_way_with_the_same_gates_changed_in_the_same_order
title: Another rule of the present state makes the same quarter turn in seven steps, crossing the drive twice more on the way, with the same gates changed in the same order
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Common rotation of the raw form" (Closet apf-seo/time-common-rotation-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. local_detour, seven_moves, at_station, perturbed_turn, all_turns, every_seventh: the rule and its turn.
 2. same_gates, interrupted, tick_allowed, both_advance, no_fixed: beside the ordinary one.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheRuleThatCrossesTheDriveTwiceMoreInEachTurn
import Theorems.Thm_APFSEO_If_a_ring_goes_by_a_rule_of_its_present_state_and_from_every_settled_start_comes_to_rest_with_its_drive_crossed_a_single_time_the_rule_is_the_ordinary_turn_of_five_steps
import Definitions.Def_APFSEO_ARuleOfThePresentStateAndAReturnWithOneCrossingOfTheDrive

set_option autoImplicit false

namespace RawOrbit

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion CompletionStudy

theorem local_detour (x : St) : allowed x (detour x) := by
  have narrow : allowed x (inner x) := by
    refine Or.inr ⟨rfl,fun j => ?_⟩
    dsimp [inner]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  unfold detour
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  split
  · exact narrow
  · exact Or.inr ⟨rfl,fun _ => Or.inr rfl⟩

theorem seven_moves (a : St) (ha : held a) :
    ∀ i : Fin 7, detour (station a i.val) = station a (i.val+1) ∧
      station a i.val ≠ station a (i.val+1) ∧ (held (station a i.val) ↔ i.val = 0) := by
  rcases four a ha with rfl|rfl|rfl|rfl <;> decide +kernel

theorem at_station (a : St) (ha : held a) (k : ℕ) (hk : k ≤ 7) :
    detour^[k] a = station a k := by
  induction k with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    exact (seven_moves a ha ⟨i,hk⟩).1

theorem perturbed_turn (a : St) (ha : held a) :
    detour^[7] a = knock a ∧ (∀ i : ℕ, 0 < i → i < 7 → ¬ held (detour^[i] a)) := by
  refine ⟨at_station a ha 7 le_rfl,?_⟩
  intro i p q
  rw [at_station a ha i (by omega)]
  exact fun h => (Nat.ne_of_gt p) ((seven_moves a ha ⟨i,q⟩).2.2.mp h)

theorem all_turns (a : St) (ha : held a) (n : ℕ) :
    detour^[7*n] a = knock^[n] a := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [show 7*(k+1) = 7+7*k by omega, Function.iterate_add_apply,ih,
      (perturbed_turn _ (complete_cycles a ha k).2).1, Function.iterate_succ_apply' knock]

theorem every_seventh (a : St) (ha : held a) (n : ℕ) :
    held (detour^[n] a) ↔ n%7 = 0 := by
  have h : n % 7 < 7 := by omega
  conv_lhs => rw [show n = n%7 + 7*(n/7) by omega,Function.iterate_add_apply,all_turns a ha,
    at_station _ (complete_cycles a ha _).2 _ (by omega)]
  exact (seven_moves _ (complete_cycles a ha (n/7)).2 ⟨n%7,h⟩).2.2

theorem same_gates (a : St) (ha : held a) (k : Fin 8) :
    (detour^[k.val] a).2 = (tick^[gateIndex k.val] a).2 := by
  rw [at_station a ha _ (by omega)]
  have e (i : ℕ) (h : i ≤ 4) : tick^[i+1] a = pulse i a := steps a ha i h
  fin_cases k
  · rfl
  · have eq := congrArg Prod.snd (e 0 (by decide)).symm
    exact eq
  · have eq := congrArg Prod.snd (e 1 (by decide)).symm
    exact eq
  · have eq := congrArg Prod.snd (e 1 (by decide)).symm
    exact eq
  · have eq := congrArg Prod.snd (e 2 (by decide)).symm
    exact eq
  · have eq := congrArg Prod.snd (e 2 (by decide)).symm
    exact eq
  · have eq := congrArg Prod.snd (e 3 (by decide)).symm
    exact eq
  · have eq := congrArg Prod.snd (e 4 (by decide)).symm
    exact eq

theorem interrupted (a : St) (ha : held a) :
    (detour^[3] a).1 ≠ (tick^[3] a).1 ∧ ¬ once detour a := by
  have diff : (detour^[3] a).1 ≠ (tick^[3] a).1 := by
    rw [at_station a ha 3 (by decide),steps a ha 2 (by decide)]
    change (!(!a.1)) ≠ (!a.1)
    cases a.1 <;> decide
  refine ⟨diff,?_⟩
  rintro ⟨n,r,d,m⟩
  exact diff (congrArg Prod.fst ((first_four local_detour ha r d m 2 (by decide)).2.trans
    (steps a ha 2 (by decide)).symm))

theorem tick_allowed (a : St) : allowed a (tick a) := by
  unfold tick
  split
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl,fun _ => Or.inr rfl⟩

theorem both_advance (a : St) (ha : held a) (n : ℕ) :
    detour^[7*n] a = tick^[5*n] a ∧ tick^[5*n] a = knock^[n] a :=
  ⟨(all_turns a ha n).trans (complete_cycles a ha n).1.symm,(complete_cycles a ha n).1⟩

theorem no_fixed (a : St) (ha : held a) (n : ℕ) :
    detour^[n] a ≠ detour^[n+1] a := by
  have ne (i : ℕ) (e : i < 7) (k : ℕ) :
      detour^[i+7*k] a ≠ detour^[i+7*k+1] a := by
    rw [show i+7*k+1 = (i+1)+7*k by omega, Function.iterate_add_apply detour i,
        Function.iterate_add_apply detour (i+1), all_turns a ha,
        at_station _ (complete_cycles a ha k).2 i (by omega),
        at_station _ (complete_cycles a ha k).2 (i+1) e]
    exact (seven_moves _ (complete_cycles a ha k).2 ⟨i,e⟩).2.1
  simpa only [Nat.mod_add_div] using ne (n%7) (by omega) (n/7)

end RawOrbit
