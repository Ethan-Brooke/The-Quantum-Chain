/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_Sibs_item_3_at_nought_links_carried_to_every_place_the_bridge_is_complex_linear_the_same_differ_by_a_complex_multiple_nought_included_and_MSG_233s_theorem_on_it
title: Sib's item 3 at nought links, in tree form and carried to every place. Row 486's bridge is complex-linear; with
 the weight and row 486's effects at a place among the readings, the same differ by a complex multiple, nought
 included; and MSG 233's theorem stands on it: a carrying of B01's objects that adds, with two complex-independent
 numbers, goes with the knock or its reverse
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 08:47 Pacific: "Yes, proceed". A direction; not a ruling.
 Sib's MSG 236 (08:30), statements 1, 3 and 4, and her check file Derive1328/SameAtNoughtLinks.lean (dab36beb…23f9),
 built at this seat. Her statement 1 and its lemmas are carried here word for word, save lin's two bound coefficient names, written c1 and c2. Her statements 3 and 4 are carried
 with one change: they are said at every place p, resting on row 488's statement 8 in place of her origin-only
 statement 2, so no ket lemma and no tube-form file is imported. Her weight_eq_zero (MSG 235's file) is carried word
 for word. MSG 233's theorem is row 485.
status: PROVED, of the definitions on file. The hypotheses of statements 3 and 4 are hypotheses: that the weight is
 among the readings (hweight); that row 486's effects at p are (heff); adding (20 Nov 13:10, on the 39); a number and
 its knock the same (hknock); the one reading, that the carrying takes the same to the same (hcarry); two
 complex-independent numbers (hspan). i against minus i is the hand, named and not counted.
statement: in words.
 1. (Sib's statement 1) What any list of row 486's steps leaves at a place, on either side, from a number held at one
    place, is the number's two complex parts times the row read from the two unit numbers.
 2. A number of weight nought is nought.
 3. The two-part reading of row 485 is row 486's cpart on each side.
 4. At every place p: if the weight is among the readings and so are row 486's effects at p, the same differ by a
    complex multiple, nought included.
 5. At every place p: MSG 233's theorem with item 3 met there. A carrying of B01's objects that adds, with two
    complex-independent numbers, goes with the knock or with its reverse.
note: Beside the chain. It puts MSG 233's theorem in the tree at nought links with its third hypothesis met by the
 occupant's knock (record 122) in place of W-04. What is left of 13:28 is the one reading (hcarry), item 4 (the
 relay's form) and the hand. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_SibsComplexReadingOfTheBridgeAtNoughtLinksAFieldAsPairsOfComplexNumbersTheStepsAndRunOnThemTwoFieldsCombinedAndANumberHeldAloneAsAMixture
import Theorems.Thm_APFOne_the_bridge_at_nought_links_with_the_occupants_knock_at_a_point_two_numbers_every_effect_weighs_alike_are_complex_multiples_at_every_place
import Theorems.Thm_APFOne_Sibs_13_28_route_a_carrying_that_adds_and_takes_a_number_and_its_knock_to_complex_multiples_goes_with_the_knock_or_its_reverse_and_from_one_reading_of_B01
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links
open Complex (I)
open APFOne.BridgeAtNought (Step run cpart reading)

namespace APFOne.SibsSameAtNoughtLinks

theorem cpart_ext (w : Num4) : cpart true w = (w.r : ℂ) + (w.x : ℂ) * I ∧ cpart false w = (w.y : ℂ) + (w.z : ℂ) * I := by
  constructor <;> apply Complex.ext <;> simp [cpart]

theorem ct (w : Num4) : cpart true w = (w.r : ℂ) + (w.x : ℂ) * I := (cpart_ext w).1
theorem cf (w : Num4) : cpart false w = (w.y : ℂ) + (w.z : ℂ) * I := (cpart_ext w).2

theorem Z_iTurn (w : Num4) : (cpart true (iTurn w), cpart false (iTurn w)) = (I * cpart true w, I * cpart false w) := by
  simp only [Prod.mk.injEq, ct, cf, iTurn, turnInPlace, qmul]
  push_cast
  constructor <;> (ring_nf; simp only [Complex.I_sq]; ring)

theorem Z_step (s : Step) (ψ : V3 → Num4) : Z (run [s] ψ) = cstep s (Z ψ) := by
  funext p
  cases s with
  | tick k =>
    simp only [run, Z, cstep, tickField, Prod.mk.injEq, ct, cf, APFPaper6.MarkWorld.relay]
    push_cast
    constructor <;> (ring_nf; simp only [Complex.I_sq]; ring)
  | knock =>
    simp only [run, Z, cstep]
    exact Z_iTurn (ψ p)
  | knockAt q =>
    simp only [run, Z, cstep, APFOne.BridgeAtNought.knockAt]
    split_ifs
    · exact Z_iTurn (ψ p)
    · rfl

theorem run_cons (s : Step) (l : List Step) (ψ : V3 → Num4) : run (s :: l) ψ = run l (run [s] ψ) := by
  cases s <;> rfl

theorem Z_run (l : List Step) (ψ : V3 → Num4) : Z (run l ψ) = crun l (Z ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons s l ih => rw [run_cons, ih, Z_step]; rfl

theorem cstep_lin (s : Step) (c1 c2 : ℂ) (F G : V3 → ℂ × ℂ) :
    cstep s (lin c1 c2 F G) = lin c1 c2 (cstep s F) (cstep s G) := by
  funext p
  cases s with
  | tick k => simp only [cstep, lin, Prod.mk.injEq]; constructor <;> ring
  | knock => simp only [cstep, lin, Prod.mk.injEq]; constructor <;> ring
  | knockAt q =>
    simp only [cstep, lin]
    split_ifs
    · simp only [Prod.mk.injEq]; constructor <;> ring
    · rfl

theorem crun_lin (l : List Step) (c1 c2 : ℂ) (F G : V3 → ℂ × ℂ) :
    crun l (lin c1 c2 F G) = lin c1 c2 (crun l F) (crun l G) := by
  induction l generalizing F G with
  | nil => rfl
  | cons s l ih => simp only [crun]; rw [cstep_lin, ih]

theorem Z_onlyAt (c : V3) (v : Num4) :
    Z (onlyAt c v) = lin (cpart true v) (cpart false v) (Z (onlyAt c APFOne.BridgeAtNought.e1))
      (Z (onlyAt c APFOne.BridgeAtNought.e2)) := by
  funext p
  by_cases h : p = c
  · subst h; simp [Z, lin, onlyAt, ct, cf, APFOne.BridgeAtNought.e1, APFOne.BridgeAtNought.e2]
  · simp [Z, lin, onlyAt, h, ct, cf]

/-- 1. **The bridge at nought links is complex-linear.** What any list leaves at a place, on either side, from a
number held at one place, is that number's two complex parts times the row read from the two unit numbers. -/
theorem what_a_list_leaves_is_the_numbers_parts_times_the_row (l : List Step) (c q : V3) (v : Num4) :
    (Z (run l (onlyAt c v)) q).1 = cpart true v * (Z (run l (onlyAt c APFOne.BridgeAtNought.e1)) q).1 +
        cpart false v * (Z (run l (onlyAt c APFOne.BridgeAtNought.e2)) q).1 ∧
    (Z (run l (onlyAt c v)) q).2 = cpart true v * (Z (run l (onlyAt c APFOne.BridgeAtNought.e1)) q).2 +
        cpart false v * (Z (run l (onlyAt c APFOne.BridgeAtNought.e2)) q).2 := by
  rw [Z_run, Z_run, Z_run, Z_onlyAt, crun_lin]
  exact ⟨rfl, rfl⟩

theorem weight_eq_zero (v : Num4) (h : weight v = 0) : v = ⟨0, 0, 0, 0⟩ := by
  simp only [weight] at h
  have hr : v.r = 0 := by nlinarith [sq_nonneg v.r, sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]
  have hx : v.x = 0 := by nlinarith [sq_nonneg v.r, sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]
  have hy : v.y = 0 := by nlinarith [sq_nonneg v.r, sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]
  have hz : v.z = 0 := by nlinarith [sq_nonneg v.r, sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]
  cases v; simp_all

open APFOne.SibsCarryingByComplexMultiples (toC cm add4 det2)

/-- 3. The two-part reading of row 485 is row 486's `cpart` on each side. -/
theorem row_485s_reading_is_row_486s_cpart (v : Num4) : toC v = (cpart true v, cpart false v) := by
  rw [ct, cf]
  rfl

/-- 4. **Item 3 at every place.** If the weight is among the readings, and so are row 486's effects at `p`, the same
differ by a complex multiple, nought included. -/
theorem at_every_place_with_the_occupants_knock_the_same_differ_by_a_complex_multiple (p : V3)
    (Same : Num4 → Num4 → Prop)
    (hweight : ∀ a b, Same a b → weight a = weight b)
    (heff : ∀ a b (ha : weight a ≠ 0) (hb : weight b ≠ 0), Same a b →
      ∀ x : APFOne.BridgeAtNought.Eff p, APFOne.BridgeAtNought.worldWeight p (pure0 a ha) x =
        APFOne.BridgeAtNought.worldWeight p (pure0 b hb) x) :
    ∀ a b, Same a b → ∃ c : ℂ, toC a = cm c (toC b) := by
  intro a b hab
  by_cases hb : weight b = 0
  · have ha : weight a = 0 := by rw [hweight a b hab, hb]
    refine ⟨0, ?_⟩
    rw [weight_eq_zero a ha, weight_eq_zero b hb]
    simp [toC, cm]
  · have ha : weight a ≠ 0 := by rw [hweight a b hab]; exact hb
    obtain ⟨c, h1, h2⟩ :=
      APFOne.BridgeAtNought.at_every_place_two_numbers_every_effect_weighs_alike_are_complex_multiples p a b ha hb
        (heff a b ha hb hab)
    refine ⟨c, ?_⟩
    rw [row_485s_reading_is_row_486s_cpart, row_485s_reading_is_row_486s_cpart, h1, h2]
    rfl

/-- 5. **MSG 233's theorem with item 3 met at every place at nought links:** a carrying of B01's objects that adds, with
two complex-independent numbers, goes with the knock or its reverse. -/
theorem at_every_place_a_carrying_of_B01s_objects_that_adds_goes_with_the_quarter_turn_up_to_the_hand (p : V3)
    (Same : Num4 → Num4 → Prop) (C : Num4 → Num4)
    (hknock : ∀ q, Same (iTurn q) q) (hcarry : ∀ a b, Same a b → Same (C a) (C b))
    (hweight : ∀ a b, Same a b → weight a = weight b)
    (heff : ∀ a b (ha : weight a ≠ 0) (hb : weight b ≠ 0), Same a b →
      ∀ x : APFOne.BridgeAtNought.Eff p, APFOne.BridgeAtNought.worldWeight p (pure0 a ha) x =
        APFOne.BridgeAtNought.worldWeight p (pure0 b hb) x)
    (hadd : ∀ a b, C (add4 a b) = add4 (C a) (C b))
    (hspan : ∃ q1 q2, det2 (toC (C q1)) (toC (C q2)) ≠ 0) :
    (∀ q, C (iTurn q) = iTurn (C q)) ∨ (∀ q, C (iTurn q) = iTurn (iTurn (iTurn (C q)))) :=
  APFOne.SibsCarryingByComplexMultiples.a_carrying_of_B01s_objects_that_adds_goes_with_the_quarter_turn_up_to_the_hand
    Same C hknock hcarry (at_every_place_with_the_occupants_knock_the_same_differ_by_a_complex_multiple p Same hweight heff)
    hadd hspan

end APFOne.SibsSameAtNoughtLinks
