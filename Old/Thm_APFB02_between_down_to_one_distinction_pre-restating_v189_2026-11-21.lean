/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-18; not gated, not reviewed)
name: APFB02_between_down_to_one_distinction
title: From B02's second sentence: between two states of which one holds no less and gains two sides, a third is held; where only one side is gained nothing is between; and every pattern of sides is held
inputs_revision: 2026-11-18.3 (the form of B02's second sentence is the one typed at 2026-11-14.1; its
 wording is unchanged; NOT restated against the other Claude seat's bundle v54)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFB02_HeldSideOrder; Def_APFB02_EachTakesBothSides (APFB02.EveryCombinationHeld).
 FOUNDATION_INPUTS.json revision 2026-11-18.3, B02, second sentence. The author, 2026-11-18 23:21 PST: "yes,
 density is going to fall out of this". RULING_fineness_across_regions_2026-11-14 ("to any fineness" is said
 across larger and larger regions; at one interface the fineness may stop).
consumes_inputs: B02's second sentence, as the hypothesis hheld. Nothing else.
statement: (a_state_is_held_between) if y holds no less than x on a family and gains the sides of two
 different distinctions of it, some state z holds no less than x, y holds no less than z, z gains the first
 side over x, and y gains the second over z. (nothing_is_between_one_gain) with no hypothesis from the
 inputs: if x and y read alike on a family but for one distinction, any state between them reads on the
 family like x or like y. (every_pattern_of_sides_is_held) with finitely many distinctions, every pattern of
 sides is the pattern some state holds. (holdsNoLess_iff_sidesHeld_le) holding no less on all the
 distinctions is the order of the patterns.
reading: this is the part of the author's "density" that does follow from the eight. At one context the held
 states are as dense as they can be: between any two that are more than one distinction apart a third is
 held, and the floor is one distinction. It is denseness of what can be held, said of one context. It is
 not yet an order in time (that needs records not to be released), and it stops at the floor, as ruled on
 2026-11-14.
not_claimed: that "holds no less" is "later"; that the state between is ever realized (B02 says held by
 some potential state); anything across two contexts; any cone of light.
-/
import Definitions.Def_APFB02_HeldSideOrder
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Basic

set_option autoImplicit false
namespace APFB02

/-- Between two states two gains apart, a third is held. -/
theorem a_state_is_held_between {X D : Type*} [DecidableEq D] (reads : D → X → Bool)
    (hheld : EveryCombinationHeld reads) (S : Finset D) (x y : X)
    (hxy : HoldsNoLess reads S x y) (d₁ d₂ : D) (h₁ : d₁ ∈ S) (h₂ : d₂ ∈ S) (hne : d₁ ≠ d₂)
    (g₁ : GainsSide reads d₁ x y) (g₂ : GainsSide reads d₂ x y) :
    ∃ z : X, HoldsNoLess reads S x z ∧ HoldsNoLess reads S z y ∧
      GainsSide reads d₁ x z ∧ GainsSide reads d₂ z y := by
  obtain ⟨z, hz⟩ := hheld S (fun d => if d = d₁ then true else reads d x)
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · intro d hd hdx
    rw [hz d hd]
    by_cases h : d = d₁
    · simp [h]
    · simp [h, hdx]
  · intro d hd hdz
    rw [hz d hd] at hdz
    by_cases h : d = d₁
    · rw [h]
      exact g₁.2
    · simp only [h, if_false] at hdz
      exact hxy d hd hdz
  · refine ⟨g₁.1, ?_⟩
    rw [hz d₁ h₁]
    simp
  · refine ⟨?_, g₂.2⟩
    rw [hz d₂ h₂]
    simp [hne.symm, g₂.1]

/-- Where only one side is gained, nothing is between. -/
theorem nothing_is_between_one_gain {X D : Type*} (reads : D → X → Bool) (S : Finset D)
    (x y z : X) (d₀ : D) (hagree : ∀ d ∈ S, d ≠ d₀ → reads d x = reads d y)
    (hxz : HoldsNoLess reads S x z) (hzy : HoldsNoLess reads S z y) :
    (∀ d ∈ S, reads d z = reads d x) ∨ (∀ d ∈ S, reads d z = reads d y) := by
  have hoff : ∀ d ∈ S, d ≠ d₀ → reads d z = reads d x := by
    intro d hd hne
    have hxy := hagree d hd hne
    by_cases hx : reads d x = true
    · rw [hx]
      exact hxz d hd hx
    · have hxf : reads d x = false := by simpa using hx
      rw [hxf]
      by_contra hzt
      have hzt' : reads d z = true := by simpa using hzt
      have hyt := hzy d hd hzt'
      rw [← hxy, hxf] at hyt
      exact absurd hyt (by decide)
  by_cases h0 : reads d₀ z = reads d₀ x
  · left
    intro d hd
    by_cases hne : d = d₀
    · rw [hne]
      exact h0
    · exact hoff d hd hne
  · right
    intro d hd
    by_cases hne : d = d₀
    · rw [hne]
      rw [hne] at hd
      by_cases hx : reads d₀ x = true
      · exact absurd ((hxz d₀ hd hx).trans hx.symm) h0
      · have hxf : reads d₀ x = false := by simpa using hx
        have hzt : reads d₀ z = true := by
          rw [hxf] at h0
          simpa using h0
        rw [hzt]
        exact (hzy d₀ hd hzt).symm
    · rw [hoff d hd hne]
      exact hagree d hd hne

/-- With finitely many distinctions, every pattern of sides is the pattern some state holds. -/
theorem every_pattern_of_sides_is_held {X D : Type*} [Fintype D] (reads : D → X → Bool)
    (hheld : EveryCombinationHeld reads) : Function.Surjective (sidesHeld reads) := by
  intro v
  obtain ⟨x, hx⟩ := hheld Finset.univ v
  exact ⟨x, funext fun d => hx d (Finset.mem_univ d)⟩

/-- Holding no less on all the distinctions is the order of the patterns. -/
theorem holdsNoLess_iff_sidesHeld_le {X D : Type*} [Fintype D] (reads : D → X → Bool) (x y : X) :
    HoldsNoLess reads Finset.univ x y ↔ sidesHeld reads x ≤ sidesHeld reads y := by
  constructor
  · intro h d
    exact Bool.le_iff_imp.mpr (h d (Finset.mem_univ d))
  · intro h d _
    exact Bool.le_iff_imp.mp (h d)

end APFB02
