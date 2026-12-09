import Derive1328.CarryingGoesWithTheKnock
import Theorems.Thm_APFSib_under_the_tube_form_a_move_by_an_even_step_is_a_turn_at_each_place_so_at_every_place_four_effects_and_their_products_tell_every_state_apart

set_option autoImplicit false
open APFPaper6.TurnRule3 APFBridge
open Complex (I)
open APFSib.CarryingAndTheKnock (toC cm)

namespace APFSib.SameIsAComplexMultiple

/-- A number not nought, held alone, as a state of the bridge. -/
def pure (v : Num4) (hv : weight v ≠ 0) : Mix :=
  ⟨1, ⟨fun _ => ((1 : ℚ), v), ⟨fun _ => ⟨by norm_num, hv⟩, by simp⟩⟩⟩

theorem rhoOf_pure (v : Num4) (hv : weight v ≠ 0) (i j : Fin 2) :
    rhoOf (pure v hv) i j = (((1 : ℝ) / (weight v : ℝ) : ℝ) : ℂ) * ket (vec v) i j := by
  show ∑ _k : Fin 1, ((((1 : ℚ) : ℝ) / (weight v : ℝ) : ℝ) : ℂ) * ket (vec v) i j = _
  simp

theorem toC_eq_vec (v : Num4) : toC v = (vec v 0, vec v 1) := by
  simp only [toC, vec, Matrix.cons_val_zero, Matrix.cons_val_one, cpart, Prod.mk.injEq]
  constructor <;> apply Complex.ext <;> simp

/-- 1. Two vectors of two complex numbers, the second not nought, whose scaled kets are equal are complex
multiples. -/
theorem equal_scaled_kets_are_complex_multiples (a b : Fin 2 → ℂ) (wa wb : ℂ) (hwa : wa ≠ 0) (hwb : wb ≠ 0)
    (hb : b ≠ 0) (h : ∀ i j, wa * (a i * star (a j)) = wb * (b i * star (b j))) :
    ∃ c : ℂ, ∀ i, a i = c * b i := by
  obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
    by_contra hall; push Not at hall; exact hb (funext hall)
  have hjj := h j j
  have hsj : star (b j) ≠ 0 := star_ne_zero.2 hj
  have haj : a j ≠ 0 := by
    intro ha; rw [ha, zero_mul, mul_zero] at hjj
    exact (mul_ne_zero hwb (mul_ne_zero hj hsj)) hjj.symm
  have hsaj : star (a j) ≠ 0 := star_ne_zero.2 haj
  refine ⟨wb * star (b j) / (wa * star (a j)), fun i => ?_⟩
  have hij := h i j
  field_simp
  linear_combination hij

theorem weight_eq_zero (v : Num4) (h : weight v = 0) : v = ⟨0, 0, 0, 0⟩ := by
  simp only [weight] at h
  have hr : v.r = 0 := by nlinarith [sq_nonneg v.r, sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]
  have hx : v.x = 0 := by nlinarith [sq_nonneg v.r, sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]
  have hy : v.y = 0 := by nlinarith [sq_nonneg v.r, sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]
  have hz : v.z = 0 := by nlinarith [sq_nonneg v.r, sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]
  cases v; simp_all

theorem vec_ne_zero (v : Num4) (hv : weight v ≠ 0) : vec v ≠ 0 := by
  intro h
  apply hv
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, cpart] at h0 h1
  have a := congrArg Complex.re h0; have b := congrArg Complex.im h0
  have c := congrArg Complex.re h1; have d := congrArg Complex.im h1
  simp at a b c d
  simp [weight, a, b, c, d]

/-- 2. Two numbers not nought held alone with one matrix are complex multiples. -/
theorem two_numbers_held_alone_with_one_matrix_are_complex_multiples (v w : Num4) (hv : weight v ≠ 0)
    (hw : weight w ≠ 0) (h : rhoOf (pure v hv) = rhoOf (pure w hw)) : ∃ c : ℂ, toC v = cm c (toC w) := by
  have hv' : ((((1 : ℝ) / (weight v : ℝ) : ℝ) : ℂ)) ≠ 0 := by
    simp only [one_div, Complex.ofReal_inv, Complex.ofReal_intCast, ne_eq, inv_eq_zero, Int.cast_eq_zero]
    exact hv
  have hw' : ((((1 : ℝ) / (weight w : ℝ) : ℝ) : ℂ)) ≠ 0 := by
    simp only [one_div, Complex.ofReal_inv, Complex.ofReal_intCast, ne_eq, inv_eq_zero, Int.cast_eq_zero]
    exact hw
  obtain ⟨c, hc⟩ := equal_scaled_kets_are_complex_multiples (vec v) (vec w) _ _ hv' hw' (vec_ne_zero w hw)
    (fun i j => by
      have := congrFun (congrFun h i) j
      rw [rhoOf_pure, rhoOf_pure] at this
      simpa [ket] using this)
  exact ⟨c, by rw [toC_eq_vec, toC_eq_vec]; simp only [cm, hc]⟩

/-- 3. **In the world of record.** Under the tube form, at every place, two numbers not nought that every effect of
the bridge weighs alike are complex multiples. -/
theorem under_the_tube_form_at_every_place_two_numbers_every_effect_weighs_alike_are_complex_multiples (p : V3)
    (v w : Num4) (hv : weight v ≠ 0) (hw : weight w ≠ 0)
    (h : ∀ x : Eff p, worldWeight APFOne.TubeForm.tubeFormLinks p (pure v hv) x =
      worldWeight APFOne.TubeForm.tubeFormLinks p (pure w hw) x) :
    ∃ c : ℂ, toC v = cm c (toC w) :=
  two_numbers_held_alone_with_one_matrix_are_complex_multiples v w hv hw
    (APFSib.CountEverywhere.under_the_tube_form_at_every_place_two_states_weighed_alike_by_every_effect_have_one_matrix
      p _ _ h)

/-- 4. **The hypothesis of MSG 233, in the world of record.** Let `Same` be "no continuation tells apart". Suppose
the weight is among the readings, and so is every effect of the bridge at some place under the tube form. Then the
same differ by a complex multiple, for every two numbers, nought included. -/
theorem in_the_world_of_record_the_same_differ_by_a_complex_multiple (p : V3) (Same : Num4 → Num4 → Prop)
    (hweight : ∀ a b, Same a b → weight a = weight b)
    (heff : ∀ a b (ha : weight a ≠ 0) (hb : weight b ≠ 0), Same a b →
      ∀ x : Eff p, worldWeight APFOne.TubeForm.tubeFormLinks p (pure a ha) x =
        worldWeight APFOne.TubeForm.tubeFormLinks p (pure b hb) x) :
    ∀ a b, Same a b → ∃ c : ℂ, toC a = cm c (toC b) := by
  intro a b hab
  by_cases hb : weight b = 0
  · have ha : weight a = 0 := by rw [hweight a b hab, hb]
    refine ⟨0, ?_⟩
    rw [weight_eq_zero a ha, weight_eq_zero b hb]
    simp [toC, cm]
  · have ha : weight a ≠ 0 := by rw [hweight a b hab]; exact hb
    exact under_the_tube_form_at_every_place_two_numbers_every_effect_weighs_alike_are_complex_multiples p a b ha hb
      (heff a b ha hb hab)

/-- 5. **MSG 233 with its third hypothesis met in the world of record.** A carrying of B01's objects that adds, with
two complex-independent numbers, goes with the knock or its reverse, where "same" is read through the weight and
the bridge's effects under the tube form at one place. -/
theorem in_the_world_of_record_a_carrying_of_B01s_objects_that_adds_goes_with_the_quarter_turn_up_to_the_hand
    (p : V3) (Same : Num4 → Num4 → Prop) (C : Num4 → Num4)
    (hknock : ∀ q, Same (APFSib.Links.iTurn q) q) (hcarry : ∀ a b, Same a b → Same (C a) (C b))
    (hweight : ∀ a b, Same a b → weight a = weight b)
    (heff : ∀ a b (ha : weight a ≠ 0) (hb : weight b ≠ 0), Same a b →
      ∀ x : Eff p, worldWeight APFOne.TubeForm.tubeFormLinks p (pure a ha) x =
        worldWeight APFOne.TubeForm.tubeFormLinks p (pure b hb) x)
    (hadd : ∀ a b, C (APFSib.CarryingAndTheKnock.add4 a b) =
      APFSib.CarryingAndTheKnock.add4 (C a) (C b))
    (hspan : ∃ q1 q2, APFSib.CarryingAndTheKnock.det2 (toC (C q1)) (toC (C q2)) ≠ 0) :
    (∀ q, C (APFSib.Links.iTurn q) = APFSib.Links.iTurn (C q)) ∨
      (∀ q, C (APFSib.Links.iTurn q) =
        APFSib.Links.iTurn (APFSib.Links.iTurn (APFSib.Links.iTurn (C q)))) :=
  APFSib.CarryingAndTheKnock.a_carrying_of_B01s_objects_that_adds_goes_with_the_quarter_turn_up_to_the_hand
    Same C hknock hcarry (in_the_world_of_record_the_same_differ_by_a_complex_multiple p Same hweight heff) hadd hspan

end APFSib.SameIsAComplexMultiple
