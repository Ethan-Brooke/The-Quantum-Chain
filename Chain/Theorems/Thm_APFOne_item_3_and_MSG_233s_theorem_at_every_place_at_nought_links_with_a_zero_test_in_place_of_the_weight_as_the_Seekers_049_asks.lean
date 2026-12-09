/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_item_3_and_MSG_233s_theorem_at_every_place_at_nought_links_with_a_zero_test_in_place_of_the_weight_as_the_Seekers_049_asks
title: Item 3 and MSG 233's theorem at every place at nought links, with a zero test in place of the weight. Same
 numbers are nought together, and row 486's effects at p are among the readings; then the same differ by a complex
 multiple, and a carrying of B01's objects that adds, with two complex-independent numbers, goes with the knock or its
 reverse. The weight being a reading gives the zero test, so this asks less than row 489
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 09:44 Pacific: "Let's integrate his findings", of the
 Seeker's work of today. A direction; not a ruling. The Seeker's 049 (inletWeight49): in his receiver two inputs of
 weights 2 and 8 have one admission profile, so the weight is not a reading there; "use a zero test in place of raw
 weight". His enough49 makes the same point for the complex-multiple premise. Row 489 (Sib's MSG 236, statements 3
 and 4, at every place) used the weight only for nought; this row replaces it by the zero test. Row 489 stays filed.
status: PROVED, of the definitions on file. The hypotheses are hypotheses: hzero, that two numbers no continuation tells
 apart are nought together; heff, that row 486's effects at p are among the readings; and for statement 3, MSG 233's
 hknock, hcarry (the one reading), adding and two complex-independent numbers. i against minus i is the hand.
statement: in words.
 1. If the weight is among the readings, the zero test holds: same numbers are nought together.
 2. At every place p: with the zero test and row 486's effects at p among the readings, the same differ by a complex
    multiple, nought included.
 3. At every place p: MSG 233's theorem with item 3 met there under the zero test.
note: Beside the chain. It asks less than row 489: statement 1 shows row 489's hypothesis gives this one's. What
 "among the readings" ranges over is still the reading named in NOTE 455: row 486's effects at any place, not only the
 original service's three keys. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_Sibs_item_3_at_nought_links_carried_to_every_place_the_bridge_is_complex_linear_the_same_differ_by_a_complex_multiple_nought_included_and_MSG_233s_theorem_on_it

set_option autoImplicit false
open APFPaper6.TurnRule3 APFSib.Links

namespace APFOne.SibsSameAtNoughtLinks

open APFOne.SibsCarryingByComplexMultiples (toC cm add4 det2)

/-- 1. If the weight is among the readings, the zero test holds. -/
theorem the_weight_as_a_reading_gives_the_zero_test (Same : Num4 → Num4 → Prop)
    (hweight : ∀ a b, Same a b → weight a = weight b) :
    ∀ a b, Same a b → (weight a = 0 ↔ weight b = 0) := by
  intro a b hab
  rw [hweight a b hab]

/-- 2. **Item 3 at every place, with a zero test.** -/
theorem at_every_place_with_a_zero_test_the_same_differ_by_a_complex_multiple (p : V3)
    (Same : Num4 → Num4 → Prop)
    (hzero : ∀ a b, Same a b → (weight a = 0 ↔ weight b = 0))
    (heff : ∀ a b (ha : weight a ≠ 0) (hb : weight b ≠ 0), Same a b →
      ∀ x : APFOne.BridgeAtNought.Eff p, APFOne.BridgeAtNought.worldWeight p (pure0 a ha) x =
        APFOne.BridgeAtNought.worldWeight p (pure0 b hb) x) :
    ∀ a b, Same a b → ∃ c : ℂ, toC a = cm c (toC b) := by
  intro a b hab
  by_cases hb : weight b = 0
  · have ha : weight a = 0 := (hzero a b hab).2 hb
    refine ⟨0, ?_⟩
    rw [weight_eq_zero a ha, weight_eq_zero b hb]
    simp [toC, cm]
  · have ha : weight a ≠ 0 := fun h => hb ((hzero a b hab).1 h)
    obtain ⟨c, h1, h2⟩ :=
      APFOne.BridgeAtNought.at_every_place_two_numbers_every_effect_weighs_alike_are_complex_multiples p a b ha hb
        (heff a b ha hb hab)
    refine ⟨c, ?_⟩
    rw [row_485s_reading_is_row_486s_cpart, row_485s_reading_is_row_486s_cpart, h1, h2]
    rfl

/-- 3. **MSG 233's theorem at every place at nought links, with a zero test.** -/
theorem at_every_place_with_a_zero_test_a_carrying_of_B01s_objects_that_adds_goes_with_the_quarter_turn_up_to_the_hand
    (p : V3) (Same : Num4 → Num4 → Prop) (C : Num4 → Num4)
    (hknock : ∀ q, Same (iTurn q) q) (hcarry : ∀ a b, Same a b → Same (C a) (C b))
    (hzero : ∀ a b, Same a b → (weight a = 0 ↔ weight b = 0))
    (heff : ∀ a b (ha : weight a ≠ 0) (hb : weight b ≠ 0), Same a b →
      ∀ x : APFOne.BridgeAtNought.Eff p, APFOne.BridgeAtNought.worldWeight p (pure0 a ha) x =
        APFOne.BridgeAtNought.worldWeight p (pure0 b hb) x)
    (hadd : ∀ a b, C (add4 a b) = add4 (C a) (C b))
    (hspan : ∃ q1 q2, det2 (toC (C q1)) (toC (C q2)) ≠ 0) :
    (∀ q, C (iTurn q) = iTurn (C q)) ∨ (∀ q, C (iTurn q) = iTurn (iTurn (iTurn (C q)))) :=
  APFOne.SibsCarryingByComplexMultiples.a_carrying_of_B01s_objects_that_adds_goes_with_the_quarter_turn_up_to_the_hand
    Same C hknock hcarry (at_every_place_with_a_zero_test_the_same_differ_by_a_complex_multiple p Same hzero heff)
    hadd hspan

end APFOne.SibsSameAtNoughtLinks
