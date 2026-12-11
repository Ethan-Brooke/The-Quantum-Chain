/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_two_ways_on_the_grid_each_by_the_rule
title: Two ways on the grid, each moving by the rule: on a pair of fields each way goes its own way; a record of the rule or a making for one way changes nothing, over its branches, in what the other can gain at any place; and B06's sentences on record-free processes hold
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. As listed in Def_APFPaper6_TwoWaysOnTheGrid. This seat's
 Thm_APFPaper6_marks_on_the_grid_a_way_between_places_meets_marks (pass 87), the statements used and
 two proofs read; Thm_APFPaper6_two_ways_at_a_place_as_a_world_with_records (pass 88). The pull-back
 seat's forms FreeOnWords and RecordedSideStill, in this tree with their bytes unchanged, imported.
status: PROVED of a SUPPLIED world. The joint at one place is ruled as a named reading (2026-11-20
 00:55 HST); a joint for each pair of places, with each way's rule on its own place, is this seat's
 and is NOT RULED. No declared input is consumed.
consumes_inputs: none.
statement:
 - (a_record_of_the_rule_for_the_first_way_is_one_to_one, ..._second_way_is_one_to_one,
   records_of_the_rule_for_the_two_ways_can_be_taken_in_either_order) the two records of the rule.
 - (a_record_of_the_rule_for_the_first_way_on_a_pair_of_fields, ..._second_way_...,
   a_making_by_the_first_way_on_a_pair_of_fields, a_making_by_the_second_way_on_a_pair_of_fields) on a
   pair of fields each way follows the one-way world of pass 87 and the other is left as it was.
 - (a_record_of_the_rule_for_the_first_way_changes_nothing_in_what_the_second_can_gain_anywhere,
   a_record_of_the_rule_for_the_second_way_changes_nothing_in_what_the_first_can_gain_anywhere) a
   record of the rule for one way, and the other way's gains at every place.
 - (what_the_second_way_can_gain_anywhere_after_a_gain_of_the_first,
   what_the_first_way_can_gain_anywhere_after_a_gain_of_the_second) the same for makings, taken over
   the places and sides the making can be at.
 - (a_fragment_that_keeps_no_record_leaves_the_records, a_fragment_that_keeps_no_record_is_one_to_one,
   a_word_that_keeps_no_record_runs_everywhere, a_word_that_keeps_no_record_leaves_the_records,
   a_word_that_keeps_no_record_is_one_to_one, keeping_no_record_costs_nothing,
   the_recorded_side_is_still, no_side_is_gained_for_nothing, a_gain_bills_one_record,
   a_gain_is_in_the_class_iff) the world with words.
not claimed: that two things at two places hold such a field; the eight declared forms of this world;
 the axes there and back; the rate of a wave; how often. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APFPaper6_TwoWaysOnTheGrid
import Definitions.Def_APFB06_FreeOnWords
import Definitions.Def_APFPaper5_K2_RecordedSideStill
import Theorems.Thm_APFPaper6_marks_on_the_grid_a_way_between_places_meets_marks
import Theorems.Thm_APFPaper6_two_ways_at_a_place_as_a_world_with_records
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper5.K2

namespace APFPaper6.TwoWaysGrid

/-! ### Small facts -/

theorem turning_nothing_is_nothing : turnFirst noJoint = noJoint := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp [turnFirst, actFirst, cmul, nadd, noJoint]

theorem nothing_can_be_gained_where_nothing_is_held (s : Bool) :
    ¬ firstOpen s noJoint ∧ ¬ secondOpen s noJoint := by
  constructor
  · cases s <;> simp [firstOpen, noJoint]
  · rintro (h | h) <;> exact TwoWays.no_side_is_open_where_nothing_is_held s h

/-! ### The two records of the rule -/

theorem a_record_of_the_rule_for_the_second_way_is_one_to_one (k : Fin 3) :
    Function.Injective (tickSecond k) := by
  intro Ψ Ψ' e
  funext p q
  have e1 : MarkGrid.tickField k (fun q' => (Ψ p q').1) =
      MarkGrid.tickField k (fun q' => (Ψ' p q').1) := by
    funext q0
    exact (Prod.mk.inj (congrFun (congrFun e p) q0)).1
  have e2 : MarkGrid.tickField k (fun q' => (Ψ p q').2) =
      MarkGrid.tickField k (fun q' => (Ψ' p q').2) := by
    funext q0
    exact (Prod.mk.inj (congrFun (congrFun e p) q0)).2
  have f1 : (Ψ p q).1 = (Ψ' p q).1 :=
    congrFun (MarkGrid.a_record_of_the_rule_sends_different_fields_to_different_fields k e1) q
  have f2 : (Ψ p q).2 = (Ψ' p q).2 :=
    congrFun (MarkGrid.a_record_of_the_rule_sends_different_fields_to_different_fields k e2) q
  exact Prod.ext f1 f2

theorem a_record_of_the_rule_for_the_first_way_is_one_to_one (k : Fin 3) :
    Function.Injective (tickFirst k) := by
  intro Ψ Ψ' e
  funext p q
  have a : (turnFirst (Ψ (MarkGrid.behind k (MarkGrid.ahead k p)) q)).1 =
      (turnFirst (Ψ' (MarkGrid.behind k (MarkGrid.ahead k p)) q)).1 :=
    (Prod.mk.inj (congrFun (congrFun e (MarkGrid.ahead k p)) q)).1
  have b : (turnFirst (Ψ (MarkGrid.ahead k (MarkGrid.behind k p)) q)).2 =
      (turnFirst (Ψ' (MarkGrid.ahead k (MarkGrid.behind k p)) q)).2 :=
    (Prod.mk.inj (congrFun (congrFun e (MarkGrid.behind k p)) q)).2
  rw [MarkGrid.the_place_behind_the_place_ahead] at a
  rw [MarkGrid.the_place_ahead_of_the_place_behind] at b
  exact the_turn_of_the_first_way_is_one_to_one (Prod.ext a b)

/-- Records of the rule for the two ways can be taken in either order. -/
theorem records_of_the_rule_for_the_two_ways_can_be_taken_in_either_order (j k : Fin 3)
    (Ψ : Field2) : tickFirst j (tickSecond k Ψ) = tickSecond k (tickFirst j Ψ) := by
  funext p q
  refine Prod.ext ?_ ?_ <;> ext <;>
    simp only [tickFirst, tickSecond, MarkGrid.tickField, turnFirst, actFirst, cmul, nadd,
      MarkWorld.relay] <;> ring

/-! ### On a pair of fields each way goes its own way -/

theorem a_record_of_the_rule_for_the_first_way_on_a_pair_of_fields (k : Fin 3)
    (ψ φ : V3 → Num4) : tickFirst k (pairField ψ φ) = pairField (MarkGrid.tickField k ψ) φ := by
  funext p q
  refine Prod.ext ?_ ?_ <;> ext <;>
    simp only [tickFirst, pairField, pairOf, MarkGrid.tickField, turnFirst, actFirst, cmul, nadd,
      MarkWorld.relay] <;> ring

theorem a_record_of_the_rule_for_the_second_way_on_a_pair_of_fields (k : Fin 3)
    (ψ φ : V3 → Num4) : tickSecond k (pairField ψ φ) = pairField ψ (MarkGrid.tickField k φ) := by
  funext p q
  refine Prod.ext ?_ ?_ <;> ext <;>
    simp only [tickSecond, pairField, pairOf, MarkGrid.tickField, cmul, MarkWorld.relay] <;> ring

theorem a_making_by_the_first_way_on_a_pair_of_fields (c : V3) (s : Bool) (ψ φ : V3 → Num4) :
    madeFirst c s (pairField ψ φ) =
      pairField (MarkGrid.onlyAt c (MarkWorld.partOn s (ψ c))) φ := by
  funext p q
  show (if p = c then gainFirst s (pairOf (ψ c) (φ q)) else noJoint) =
    pairOf (if p = c then MarkWorld.partOn s (ψ c) else ⟨0, 0, 0, 0⟩) (φ q)
  by_cases h : p = c
  · simp only [if_pos h]
    exact a_gain_by_the_first_way_on_a_pair s (ψ c) (φ q)
  · simp only [if_neg h]
    refine Prod.ext ?_ ?_ <;> ext <;> simp [noJoint, pairOf, cmul]

theorem a_making_by_the_second_way_on_a_pair_of_fields (c : V3) (t : Bool) (ψ φ : V3 → Num4) :
    madeSecond c t (pairField ψ φ) =
      pairField ψ (MarkGrid.onlyAt c (MarkWorld.partOn t (φ c))) := by
  funext p q
  show (if q = c then gainSecond t (pairOf (ψ p) (φ c)) else noJoint) =
    pairOf (ψ p) (if q = c then MarkWorld.partOn t (φ c) else ⟨0, 0, 0, 0⟩)
  by_cases h : q = c
  · simp only [if_pos h]
    exact a_gain_by_the_second_way_on_a_pair t (ψ p) (φ c)
  · simp only [if_neg h]
    refine Prod.ext ?_ ?_ <;> ext <;> simp [noJoint, pairOf, cmul]

/-! ### One way and the other, at any places -/

/-- A record of the rule for the first way changes nothing in what the second can gain, at any
place. -/
theorem a_record_of_the_rule_for_the_first_way_changes_nothing_in_what_the_second_can_gain_anywhere
    (k : Fin 3) (t : Bool) (q : V3) (Ψ : Field2) :
    canSecond t q (tickFirst k Ψ) ↔ canSecond t q Ψ := by
  constructor
  · rintro ⟨p, h | h⟩
    · exact ⟨MarkGrid.behind k p,
        (a_turn_of_the_first_way_changes_nothing_in_what_the_second_can_gain t _).mp (Or.inl h)⟩
    · exact ⟨MarkGrid.ahead k p,
        (a_turn_of_the_first_way_changes_nothing_in_what_the_second_can_gain t _).mp (Or.inr h)⟩
  · rintro ⟨p, h⟩
    rcases (a_turn_of_the_first_way_changes_nothing_in_what_the_second_can_gain t (Ψ p q)).mpr h
      with h' | h'
    · refine ⟨MarkGrid.ahead k p, Or.inl ?_⟩
      show MarkWorld.SideOpen t (turnFirst (Ψ (MarkGrid.behind k (MarkGrid.ahead k p)) q)).1
      rw [MarkGrid.the_place_behind_the_place_ahead]
      exact h'
    · refine ⟨MarkGrid.behind k p, Or.inr ?_⟩
      show MarkWorld.SideOpen t (turnFirst (Ψ (MarkGrid.ahead k (MarkGrid.behind k p)) q)).2
      rw [MarkGrid.the_place_ahead_of_the_place_behind]
      exact h'

/-- A record of the rule leaves something somewhere exactly when something was held somewhere. -/
theorem a_record_of_the_rule_leaves_something_iff_something_was_there (k : Fin 3)
    (f : V3 → Num4) :
    (∃ q : V3, MarkGrid.tickField k f q ≠ ⟨0, 0, 0, 0⟩) ↔ ∃ q : V3, f q ≠ ⟨0, 0, 0, 0⟩ := by
  have hz : MarkGrid.tickField k (fun _ => (⟨0, 0, 0, 0⟩ : Num4)) = fun _ => ⟨0, 0, 0, 0⟩ := by
    funext q
    ext <;> simp [MarkGrid.tickField, MarkWorld.relay]
  constructor
  · rintro ⟨q, hq⟩
    by_contra hne
    have hf : f = fun _ => ⟨0, 0, 0, 0⟩ := by
      funext q'
      by_contra h
      exact hne ⟨q', h⟩
    rw [hf, hz] at hq
    exact hq rfl
  · rintro ⟨q, hq⟩
    by_contra hne
    have ht : MarkGrid.tickField k f = MarkGrid.tickField k (fun _ => ⟨0, 0, 0, 0⟩) := by
      rw [hz]
      funext q'
      by_contra h
      exact hne ⟨q', h⟩
    have hf := MarkGrid.a_record_of_the_rule_sends_different_fields_to_different_fields k ht
    rw [hf] at hq
    exact hq rfl

/-- A record of the rule for the second way changes nothing in what the first can gain, at any
place. -/
theorem a_record_of_the_rule_for_the_second_way_changes_nothing_in_what_the_first_can_gain_anywhere
    (k : Fin 3) (s : Bool) (p : V3) (Ψ : Field2) :
    canFirst s p (tickSecond k Ψ) ↔ canFirst s p Ψ := by
  cases s
  · exact a_record_of_the_rule_leaves_something_iff_something_was_there k (fun q' => (Ψ p q').2)
  · exact a_record_of_the_rule_leaves_something_iff_something_was_there k (fun q' => (Ψ p q').1)

theorem what_is_left_after_a_gain_of_the_first_could_be_gained_before (t s : Bool) (J : Joint2)
    (h : secondOpen t (gainFirst s J)) : secondOpen t J := by
  cases s
  · rcases h with h | h
    · exact absurd h (TwoWays.no_side_is_open_where_nothing_is_held t)
    · exact Or.inr h
  · rcases h with h | h
    · exact Or.inl h
    · exact absurd h (TwoWays.no_side_is_open_where_nothing_is_held t)

theorem what_is_left_after_a_gain_of_the_second_could_be_gained_before (s t : Bool) (J : Joint2)
    (h : firstOpen s (gainSecond t J)) : firstOpen s J := by
  have hz : MarkWorld.partOn t (⟨0, 0, 0, 0⟩ : Num4) = ⟨0, 0, 0, 0⟩ := by cases t <;> rfl
  cases s
  · intro e
    apply h
    show MarkWorld.partOn t J.2 = ⟨0, 0, 0, 0⟩
    rw [e, hz]
  · intro e
    apply h
    show MarkWorld.partOn t J.1 = ⟨0, 0, 0, 0⟩
    rw [e, hz]

/-- The second way can gain a side at a place exactly when, for some place and side the first way can
gain, it can gain it there after the first way has. -/
theorem what_the_second_way_can_gain_anywhere_after_a_gain_of_the_first (t : Bool) (q : V3)
    (Ψ : Field2) :
    canSecond t q Ψ ↔
      ∃ (p : V3) (s : Bool), canFirst s p Ψ ∧ canSecond t q (madeFirst p s Ψ) := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨s, h1, h2⟩ := (what_the_second_way_can_gain_after_a_gain_of_the_first t (Ψ p q)).mp h
    refine ⟨p, s, ⟨q, h1⟩, ⟨p, ?_⟩⟩
    show secondOpen t (if p = p then gainFirst s (Ψ p q) else noJoint)
    rw [if_pos rfl]
    exact h2
  · rintro ⟨p, s, _, ⟨p', h⟩⟩
    have h' : secondOpen t (if p' = p then gainFirst s (Ψ p q) else noJoint) := h
    by_cases e : p' = p
    · rw [if_pos e] at h'
      exact ⟨p, what_is_left_after_a_gain_of_the_first_could_be_gained_before t s _ h'⟩
    · rw [if_neg e] at h'
      exact absurd h' (nothing_can_be_gained_where_nothing_is_held t).2

/-- The same with the ways exchanged. -/
theorem what_the_first_way_can_gain_anywhere_after_a_gain_of_the_second (s : Bool) (p : V3)
    (Ψ : Field2) :
    canFirst s p Ψ ↔
      ∃ (q : V3) (t : Bool), canSecond t q Ψ ∧ canFirst s p (madeSecond q t Ψ) := by
  constructor
  · rintro ⟨q, h⟩
    obtain ⟨t, h1, h2⟩ := (what_the_first_way_can_gain_after_a_gain_of_the_second s (Ψ p q)).mp h
    refine ⟨q, t, ⟨p, h1⟩, ⟨q, ?_⟩⟩
    show firstOpen s (if q = q then gainSecond t (Ψ p q) else noJoint)
    rw [if_pos rfl]
    exact h2
  · rintro ⟨q, t, _, ⟨q', h⟩⟩
    have h' : firstOpen s (if q' = q then gainSecond t (Ψ p q) else noJoint) := h
    by_cases e : q' = q
    · rw [if_pos e] at h'
      exact ⟨q, what_is_left_after_a_gain_of_the_second_could_be_gained_before s t _ h'⟩
    · rw [if_neg e] at h'
      exact absurd h' (nothing_can_be_gained_where_nothing_is_held s).1

/-! ### The world with words -/

theorem a_fragment_that_keeps_no_record_leaves_the_records {h k : Ctx} (f : Fr h k)
    (hf : kf f = ∅) (x : St) : runs f x ∧ (act f x).1 = x.1 := by
  cases f with
  | rd w p s => exact absurd hf (Finset.singleton_ne_empty _)
  | mk w p s => exact absurd hf (Finset.singleton_ne_empty _)
  | tick1 => exact ⟨trivial, rfl⟩
  | tick2 => exact ⟨trivial, rfl⟩

theorem a_fragment_that_keeps_no_record_is_one_to_one {h k : Ctx} (f : Fr h k) (hf : kf f = ∅)
    (x x' : St) (e : act f x = act f x') : x = x' := by
  cases f with
  | rd w p s => exact absurd hf (Finset.singleton_ne_empty _)
  | mk w p s => exact absurd hf (Finset.singleton_ne_empty _)
  | tick1 =>
      have e' : ((x.1, tickFirst _ x.2) : St) = (x'.1, tickFirst _ x'.2) := e
      exact Prod.ext (Prod.mk.inj e').1
        (a_record_of_the_rule_for_the_first_way_is_one_to_one _ (Prod.mk.inj e').2)
  | tick2 =>
      have e' : ((x.1, tickSecond _ x.2) : St) = (x'.1, tickSecond _ x'.2) := e
      exact Prod.ext (Prod.mk.inj e').1
        (a_record_of_the_rule_for_the_second_way_is_one_to_one _ (Prod.mk.inj e').2)

theorem a_word_that_keeps_no_record_runs_everywhere (k : Ctx) : {g h : Ctx} →
    (W : Word Fr g h) → keptByFragments (Rec := fun _ => Rc) keptFrag k W = ∅ →
    ∀ x : St, ∃ y : St, Executes step W x y
  | _, _, Word.nil _, _, x => ⟨x, rfl⟩
  | _, _, @Word.cons _ _ _ _ _ f w, hk, x => by
      have hk' : kf f ∪ keptByFragments (Rec := fun _ => Rc) keptFrag k w = ∅ := hk
      have hf : kf f = ∅ := (Finset.union_eq_empty.mp hk').1
      have hw : keptByFragments (Rec := fun _ => Rc) keptFrag k w = ∅ :=
        (Finset.union_eq_empty.mp hk').2
      obtain ⟨y, hy⟩ := a_word_that_keeps_no_record_runs_everywhere k w hw (act f x)
      exact ⟨y, act f x, ⟨(a_fragment_that_keeps_no_record_leaves_the_records f hf x).1, rfl⟩, hy⟩

theorem a_word_that_keeps_no_record_leaves_the_records (k : Ctx) : {g h : Ctx} →
    (W : Word Fr g h) → keptByFragments (Rec := fun _ => Rc) keptFrag k W = ∅ →
    ∀ x y : St, Executes step W x y → y.1 = x.1
  | _, _, Word.nil _, _, x, y, h => by
      have e : x = y := h
      rw [e]
  | _, _, @Word.cons _ _ _ _ _ f w, hk, x, y, h => by
      obtain ⟨y1, hy1, hrest⟩ := h
      have hk' : kf f ∪ keptByFragments (Rec := fun _ => Rc) keptFrag k w = ∅ := hk
      have hf : kf f = ∅ := (Finset.union_eq_empty.mp hk').1
      have hw : keptByFragments (Rec := fun _ => Rc) keptFrag k w = ∅ :=
        (Finset.union_eq_empty.mp hk').2
      have ih := a_word_that_keeps_no_record_leaves_the_records k w hw y1 y hrest
      have e1 : y1 = act f x := hy1.2
      rw [e1] at ih
      exact ih.trans (a_fragment_that_keeps_no_record_leaves_the_records f hf x).2

theorem a_word_that_keeps_no_record_is_one_to_one (k : Ctx) : {g h : Ctx} →
    (W : Word Fr g h) → keptByFragments (Rec := fun _ => Rc) keptFrag k W = ∅ →
    ∀ x x' y : St, Executes step W x y → Executes step W x' y → x = x'
  | _, _, Word.nil _, _, x, x', y, h, h' => by
      have e : x = y := h
      have e' : x' = y := h'
      rw [e, e']
  | _, _, @Word.cons _ _ _ _ _ f w, hk, x, x', y, h, h' => by
      obtain ⟨y1, hy1, hrest⟩ := h
      obtain ⟨y1', hy1', hrest'⟩ := h'
      have hk' : kf f ∪ keptByFragments (Rec := fun _ => Rc) keptFrag k w = ∅ := hk
      have hf : kf f = ∅ := (Finset.union_eq_empty.mp hk').1
      have hw : keptByFragments (Rec := fun _ => Rc) keptFrag k w = ∅ :=
        (Finset.union_eq_empty.mp hk').2
      have ih : y1 = y1' := a_word_that_keeps_no_record_is_one_to_one k w hw y1 y1' y hrest hrest'
      have e1 : y1 = act f x := hy1.2
      have e1' : y1' = act f x' := hy1'.2
      exact a_fragment_that_keeps_no_record_is_one_to_one f hf x x' (by rw [← e1, ← e1', ih])

/-- A process that keeps no record costs nothing. -/
theorem keeping_no_record_costs_nothing :
    APFB06.FreeOnWords (Rec := fun _ => Rc) resource calibration keptFrag := by
  intro g w hk
  show (((keptByFragments (Rec := fun _ => Rc) keptFrag g w.2).card : ℕ) : NNReal) = 0
  rw [hk, Finset.card_empty, Nat.cast_zero]

/-- A closed word that keeps no record leaves the side of every listed distinction as it was. -/
theorem the_recorded_side_is_still (listed : (g : Ctx) → Finset (Bool × V3 × Bool)) :
    RecordedSideStill (Rec := fun _ => Rc) (Dn := fun _ => Bool × V3 × Bool) step keptFrag readSide
      listed := by
  intro g W x y d hk hex _
  have h := a_word_that_keeps_no_record_leaves_the_records g W hk x y hex
  show y.1 (recOf d.1 g d.2.1 d.2.2) = x.1 (recOf d.1 g d.2.1 d.2.2)
  rw [h]

theorem no_side_is_gained_for_nothing (listed : (g : Ctx) → Finset (Bool × V3 × Bool)) :
    NoFreeGain (Rec := fun _ => Rc) (Dn := fun _ => Bool × V3 × Bool) step keptFrag readSide
      listed := by
  intro g W x y d hk hex hd hx
  rw [the_recorded_side_is_still listed g W x y d hk hex hd]
  exact hx

/-- A gain bills one record. -/
theorem a_gain_bills_one_record (c : Ctx) (w : Bool) (p : V3) (s : Bool) :
    calibration c (resource c (gain c w p s)) = 1 := by
  have h : resource c (gain c w p s) = {recOf w c p s} := by
    simp [resource, gain, Word.single, keptByFragments, keptFrag, kf]
  rw [h]
  simp [calibration]

/-- A gain is in the continuation class exactly when that way can gain that side at that place and
the capacity allows one record. -/
theorem a_gain_is_in_the_class_iff (C : NNReal) (c : Ctx) (w : Bool) (p : V3) (s : Bool) (x : St) :
    InClass C c x (gain c w p s) ↔ canGain w s p x.2 ∧ 1 ≤ C := by
  constructor
  · rintro ⟨⟨_, _, ⟨hr, _⟩, _⟩, hb⟩
    refine ⟨hr, ?_⟩
    rw [a_gain_bills_one_record] at hb
    exact hb
  · rintro ⟨ho, hC⟩
    refine ⟨⟨made c w p s x, made c w p s x, ⟨ho, rfl⟩, rfl⟩, ?_⟩
    rw [a_gain_bills_one_record]
    exact hC

end APFPaper6.TwoWaysGrid
