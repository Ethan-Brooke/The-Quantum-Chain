/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-18; not gated, not reviewed)
name: APFPaper6_one_context_is_not_a_two_way_world
title: At one context B02's second sentence holds everything between, the cone read there is "at most one side gained", every distinction is a way of its own, a context of exactly two distinctions is an order with two ways, and a context of three or more fills none
inputs_revision: 2026-11-18.3 (the form of B02's second sentence is the one typed at 2026-11-14.1; its
 wording is unchanged; NOT restated against the other Claude seat's bundle v54)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_OrderCone, Def_APFB02_HeldSideOrder, Thm_APFPaper6_cone_from_the_order,
 Thm_APFPaper6_two_way_cone, Thm_APFB02_between_down_to_one_distinction. FOUNDATION_INPUTS.json revision
 2026-11-18.3, B02, second sentence. The author, 2026-11-18 23:21 PST ("yes, density is going to fall out of
 this") and 2026-11-14 ("jointness stops at pairs", RULING_jointness_stops_at_pairs_2026-11-14, read by
 levels since).
consumes_inputs: B02's second sentence, as the hypothesis hheld of the_sides_held_hold_all_between and
 on_the_cone_at_one_context_iff. The other results are about patterns of sides and consume nothing.
statement: (gain_of_le_of_ne, not_true_le_false) of two sides in order and different, the first is false and
 the second true; true is not below false.
 (pattern_onCone_iff) for patterns of sides, t is on the cone of s exactly when t holds no less and at most
 one distinction differs. (the_sides_held_hold_all_between) under B02's second sentence, with finitely many
 distinctions, the patterns the states hold are all the patterns between. (on_the_cone_at_one_context_iff)
 so for two states, on the cone means holds no less and gains at most one side.
 (one_side_is_on_the_cone_of_none, two_single_sides_are_not_ordered) the pattern holding one side is on the
 cone of the pattern holding none, and two such patterns for different distinctions are not ordered.
 (a_context_of_three_fills_no_two_way_world) where there are three different distinctions, no placing of
 the patterns of sides in a product of two linear orders holds everything between.
 (a_context_of_two_fills_a_two_way_world) where there are exactly two distinctions, the patterns of sides
 are placed in the product of two two-valued orders with everything between held.
reading: the denseness that the inputs give is real, and it is the denseness the cone needs
 (Thm_APFPaper6_cone_from_the_order). But the cone it serves at one context is not the cone of light. There
 each distinction is a way of its own, as many ways as distinctions, and from three on that is no world
 with two ways. So the cone of light is not the order of sides at one context. If it is an order of
 records at all, it is an order across contexts, and no such order is typed anywhere on file.
not_claimed: that two is the number of ways of the world; that a cone in three dimensions of space is a
 product of ways (it is not); anything on why pairs are singled out.
-/
import Definitions.Def_APFPaper6_OrderCone
import Definitions.Def_APFB02_HeldSideOrder
import Theorems.Thm_APFPaper6_cone_from_the_order
import Theorems.Thm_APFPaper6_two_way_cone
import Theorems.Thm_APFB02_between_down_to_one_distinction
import Mathlib.Data.Bool.Basic
import Mathlib.Order.Basic

set_option autoImplicit false
namespace APFPaper6.OneContext

open APFPaper6.OrderCone

theorem gain_of_le_of_ne {a b : Bool} (hle : a ≤ b) (hne : a ≠ b) : a = false ∧ b = true := by
  revert hle hne
  cases a <;> cases b <;> decide

theorem not_true_le_false : ¬ ((true : Bool) ≤ false) := by decide

/-- For patterns of sides: on the cone means holds no less and at most one distinction differs. -/
theorem pattern_onCone_iff {D : Type*} [DecidableEq D] (s t : D → Bool) :
    OnCone s t ↔ s ≤ t ∧ ∀ d d' : D, s d ≠ t d → s d' ≠ t d' → d = d' := by
  constructor
  · rintro ⟨hle, hch⟩
    refine ⟨hle, ?_⟩
    intro d d' hd hd'
    by_contra hne
    obtain ⟨hs, ht⟩ := gain_of_le_of_ne (hle d) hd
    obtain ⟨hs', ht'⟩ := gain_of_le_of_ne (hle d') hd'
    have hne' : d' ≠ d := fun h => hne h.symm
    have hp : Function.update s d true ∈ Set.Icc s t := by
      constructor
      · intro e
        by_cases he : e = d
        · rw [he, Function.update_self, hs]
          exact Bool.false_le _
        · rw [Function.update_of_ne he]
      · intro e
        by_cases he : e = d
        · rw [he, Function.update_self, ht]
        · rw [Function.update_of_ne he]
          exact hle e
    have hq : Function.update s d' true ∈ Set.Icc s t := by
      constructor
      · intro e
        by_cases he : e = d'
        · rw [he, Function.update_self, hs']
          exact Bool.false_le _
        · rw [Function.update_of_ne he]
      · intro e
        by_cases he : e = d'
        · rw [he, Function.update_self, ht']
        · rw [Function.update_of_ne he]
          exact hle e
    have hpq : Function.update s d true ≠ Function.update s d' true := by
      intro h
      have h' := congrFun h d
      rw [Function.update_self, Function.update_of_ne hne, hs] at h'
      exact absurd h' (by decide)
    rcases hch hp hq hpq with h | h
    · have h' := h d
      rw [Function.update_self, Function.update_of_ne hne, hs] at h'
      exact not_true_le_false h'
    · have h' := h d'
      rw [Function.update_self, Function.update_of_ne hne', hs'] at h'
      exact not_true_le_false h'
  · rintro ⟨hle, hone⟩
    refine ⟨hle, ?_⟩
    have key : ∀ a ∈ Set.Icc s t, a = s ∨ a = t := by
      intro a ha
      by_cases hex : ∃ d, a d ≠ s d
      · obtain ⟨d, hd⟩ := hex
        right
        funext e
        by_contra he
        have hsd : s d ≠ t d := by
          intro h
          exact hd (le_antisymm (le_of_le_of_eq (ha.2 d) h.symm) (ha.1 d))
        have hse : s e ≠ t e := by
          intro h
          exact he (le_antisymm (ha.2 e) (le_of_eq_of_le h.symm (ha.1 e)))
        have hde : d = e := hone d e hsd hse
        rw [← hde] at he
        revert hd he hsd
        cases a d <;> cases s d <;> cases t d <;> decide
      · left
        funext d
        by_contra hd
        exact hex ⟨d, hd⟩
    intro a ha b hb hab
    rcases key a ha with ha' | ha' <;> rcases key b hb with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hab
    · left
      rw [ha', hb']
      exact hle
    · right
      rw [ha', hb']
      exact hle
    · exact absurd (ha'.trans hb'.symm) hab

/-- Under B02's second sentence the patterns the states hold are all the patterns between. -/
theorem the_sides_held_hold_all_between {X D : Type*} [Fintype D] (reads : D → X → Bool)
    (hheld : APFB02.EveryCombinationHeld reads) : HoldsAllBetween (APFB02.sidesHeld reads) :=
  fun _ _ p _ _ => APFB02.every_pattern_of_sides_is_held reads hheld p

/-- At one context, on the cone means holds no less and gains at most one side. -/
theorem on_the_cone_at_one_context_iff {X D : Type*} [DecidableEq D] (reads : D → X → Bool)
    (x y : X) :
    OnCone (APFB02.sidesHeld reads x) (APFB02.sidesHeld reads y) ↔
      APFB02.sidesHeld reads x ≤ APFB02.sidesHeld reads y ∧
      ∀ d d' : D, reads d x ≠ reads d y → reads d' x ≠ reads d' y → d = d' :=
  pattern_onCone_iff _ _

theorem one_side_is_on_the_cone_of_none {D : Type*} [DecidableEq D] (d : D) :
    OnCone (APFB02.noSides D) (APFB02.oneSide d) := by
  rw [pattern_onCone_iff]
  constructor
  · intro e
    exact Bool.false_le _
  · intro a b ha hb
    have ha' : a = d := by
      by_contra h
      apply ha
      simp [APFB02.noSides, APFB02.oneSide, h]
    have hb' : b = d := by
      by_contra h
      apply hb
      simp [APFB02.noSides, APFB02.oneSide, h]
    rw [ha', hb']

theorem two_single_sides_are_not_ordered {D : Type*} [DecidableEq D] (a b : D) (hab : a ≠ b) :
    ¬ (APFB02.oneSide a ≤ APFB02.oneSide b) := by
  intro h
  have h' := h a
  simp [APFB02.oneSide, hab] at h'
  exact not_true_le_false h'

/-- A context of three or more distinctions fills no order with two ways. -/
theorem a_context_of_three_fills_no_two_way_world {D α β : Type*} [DecidableEq D]
    [LinearOrder α] [LinearOrder β] (d₁ d₂ d₃ : D) (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃)
    (h23 : d₂ ≠ d₃) (e : (D → Bool) ↪o α × β) : ¬ HoldsAllBetween e := by
  intro hall
  have c1 := (onCone_placed_iff e hall _ _).mpr (one_side_is_on_the_cone_of_none d₁)
  have c2 := (onCone_placed_iff e hall _ _).mpr (one_side_is_on_the_cone_of_none d₂)
  have c3 := (onCone_placed_iff e hall _ _).mpr (one_side_is_on_the_cone_of_none d₃)
  rcases APFPaper6.TwoWayWorld.two_of_three_on_a_cone_are_ordered _ _ _ _ c1 c2 c3 with
    (h | h) | (h | h) | (h | h)
  · exact two_single_sides_are_not_ordered d₁ d₂ h12 (e.le_iff_le.mp h)
  · exact two_single_sides_are_not_ordered d₂ d₁ h12.symm (e.le_iff_le.mp h)
  · exact two_single_sides_are_not_ordered d₁ d₃ h13 (e.le_iff_le.mp h)
  · exact two_single_sides_are_not_ordered d₃ d₁ h13.symm (e.le_iff_le.mp h)
  · exact two_single_sides_are_not_ordered d₂ d₃ h23 (e.le_iff_le.mp h)
  · exact two_single_sides_are_not_ordered d₃ d₂ h23.symm (e.le_iff_le.mp h)

/-- A context of exactly two distinctions does fill an order with two ways. -/
theorem a_context_of_two_fills_a_two_way_world {D : Type*} [DecidableEq D] (d₁ d₂ : D)
    (hne : d₁ ≠ d₂) (hall : ∀ d : D, d = d₁ ∨ d = d₂) :
    ∃ e : (D → Bool) ↪o Bool × Bool, HoldsAllBetween e := by
  have hf : ∀ s t : D → Bool, ((s d₁, s d₂) : Bool × Bool) ≤ (t d₁, t d₂) ↔ s ≤ t := by
    intro s t
    constructor
    · intro h d
      rcases hall d with hd | hd
      · rw [hd]
        exact (Prod.le_def.mp h).1
      · rw [hd]
        exact (Prod.le_def.mp h).2
    · intro h
      exact Prod.le_def.mpr ⟨h d₁, h d₂⟩
  refine ⟨OrderEmbedding.ofMapLEIff (fun s : D → Bool => (s d₁, s d₂)) hf, ?_⟩
  intro _ _ p _ _
  refine ⟨fun d => if d = d₁ then p.1 else p.2, ?_⟩
  show ((if d₁ = d₁ then p.1 else p.2, if d₂ = d₁ then p.1 else p.2) : Bool × Bool) = p
  simp [hne.symm]

end APFPaper6.OneContext
