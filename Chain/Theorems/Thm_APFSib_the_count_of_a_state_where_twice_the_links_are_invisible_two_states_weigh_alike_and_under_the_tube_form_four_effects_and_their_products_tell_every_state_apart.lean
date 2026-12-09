/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed, not filed in the tree)
name: APFSib_the_count_of_a_state_where_twice_the_links_are_invisible_two_states_weigh_alike_and_under_the_tube_form_four_effects_and_their_products_tell_every_state_apart
title: The count of a state at a place. Where twice the links are an invisible pattern, at every place, two states of the bridge with different matrices are weighed alike by every effect, and no product of two effects weighs the correlation along x. Under the tube form, at the origin, four effects tell every two hermitian matrices apart, so every two states with different matrices, and the kronecker products of two effects tell every two hermitian four by four matrices apart: sixteen numbers from four and four
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 19:57 Pacific, on the earlier thread on Kolmogorov complexity; 20:01:
 "Take your time to thorough. You don't need to skip ahead to the tube proceed as advised", on this seat's advice to
 check the K list for a composite clause and to type the gap at even links. The far end's forms
 (Def_APFTarget_TheFarEndPaper5sSoundFragmentAndItsFourSaturationConditionsAsNamedFurtherKs): KTensor and item (v)
 for composites, KSaturation for one fragment. The bridge, row 112; row 116 (two ways at a place, with products);
 row 119 (the tube form's witness row); this seat's file of 19:52 (invisible patterns). Hardy and Wootters,
 "Limited holism and real-vector-space quantum theory" (arXiv:1005.4870), for the count: a composite's numbers are
 its parts' numbers multiplied exactly when products of the parts' effects read it whole.
status: Theorems about the bridge as the builder filed it, at the links named. Nothing is derived from the inputs.
statement: in words.
 1. Where twice the links are an invisible pattern, at every place, the raw numbers with both parts one and with
    the part against turned over are two states of the bridge with different matrices that every effect weighs
    alike. So the effects read at most three of a state's four numbers there.
 2. There, no kronecker product of two effects of the bridge weighs X ⊗ X: its trace against X ⊗ X is nought.
 3. Under the tube form, at the origin, four effects tell every two hermitian matrices apart: no tick read with the
    axis, no tick read against it, one tick along the first axis read ahead with the axis, and row 119's four ticks
    read against the axis. So two states of the bridge that every effect weighs alike there have one matrix.
 4. Under the tube form, at the origin, the kronecker products of two effects tell every two hermitian four by four
    matrices apart.
note: This is the count, not the closure reading: 3 and 4 say the effects read every number of a state, not that
 every effect is approached; the effect clause stays open. Under the tube form only the origin is typed. The far
 end asks KTensor and item (v) of composites, which row 116 meets through any links, the even ones included, and
 asks the closure reading of the one way's fragment only; no clause asks a composite's effects to be read whole.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_a_word_cannot_see_a_half_turn_through_every_square_or_a_checkerboard_of_opposite_quarter_turns_and_where_twice_the_links_are_such_a_pattern_every_effect_is_real
set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFSib.Tomography
open APFBridge

theorem tr_two (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    APFTarget.tr (A * B) = A 0 0 * B 0 0 + A 0 1 * B 1 0 + (A 1 0 * B 0 1 + A 1 1 * B 1 1) := by
  simp [APFTarget.tr, Matrix.mul_apply, Fin.sum_univ_two]

/-- An effect whose off-corner has real part nought weighs the two states along the first axis alike. -/
theorem weights_along_x (E : Matrix (Fin 2) (Fin 2) ℂ) (hE : E 1 0 = star (E 0 1)) (h : (E 0 1).re = 0) :
    (APFTarget.tr (Matrix.of ![![(1 / 2 : ℂ), 1 / 2], ![1 / 2, 1 / 2]] * E)).re =
      (APFTarget.tr (Matrix.of ![![(1 / 2 : ℂ), -1 / 2], ![-1 / 2, 1 / 2]] * E)).re := by
  rw [tr_two, tr_two, hE]
  simp [Complex.star_def, h]

theorem mix_plus_ok :
    (∀ i : Fin 1, 0 ≤ ((![((1 : ℚ), (⟨1, 0, 1, 0⟩ : Num4))] : Fin 1 → ℚ × Num4) i).1 ∧
      weight ((![((1 : ℚ), (⟨1, 0, 1, 0⟩ : Num4))] : Fin 1 → ℚ × Num4) i).2 ≠ 0) ∧
      ∑ i, ((![((1 : ℚ), (⟨1, 0, 1, 0⟩ : Num4))] : Fin 1 → ℚ × Num4) i).1 = 1 := by
  refine ⟨fun i => ⟨by fin_cases i; norm_num, by fin_cases i; decide⟩, by simp⟩

theorem mix_minus_ok :
    (∀ i : Fin 1, 0 ≤ ((![((1 : ℚ), (⟨1, 0, -1, 0⟩ : Num4))] : Fin 1 → ℚ × Num4) i).1 ∧
      weight ((![((1 : ℚ), (⟨1, 0, -1, 0⟩ : Num4))] : Fin 1 → ℚ × Num4) i).2 ≠ 0) ∧
      ∑ i, ((![((1 : ℚ), (⟨1, 0, -1, 0⟩ : Num4))] : Fin 1 → ℚ × Num4) i).1 = 1 := by
  refine ⟨fun i => ⟨by fin_cases i; norm_num, by fin_cases i; decide⟩, by simp⟩

theorem rhoOf_plus :
    rhoOf ⟨1, ⟨![((1 : ℚ), (⟨1, 0, 1, 0⟩ : Num4))], mix_plus_ok⟩⟩ =
      Matrix.of ![![(1 / 2 : ℂ), 1 / 2], ![1 / 2, 1 / 2]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhoOf, ket, vec, cpart, weight] <;> apply Complex.ext <;> simp

theorem rhoOf_minus :
    rhoOf ⟨1, ⟨![((1 : ℚ), (⟨1, 0, -1, 0⟩ : Num4))], mix_minus_ok⟩⟩ =
      Matrix.of ![![(1 / 2 : ℂ), -1 / 2], ![-1 / 2, 1 / 2]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhoOf, ket, vec, cpart, weight] <;> apply Complex.ext <;> simp <;> norm_num

/-- Where twice the links are an invisible pattern, at every place: two states of the bridge with different matrices,
the raw numbers with both parts one and with the part against turned over, that every effect weighs alike. -/
theorem where_twice_the_links_are_invisible_two_states_with_different_matrices_weigh_alike_on_every_effect
    (L : APFOne.Quarter.LinksQ)
    (h1 : ∀ k j q, 2 * L k (ahead j (ahead j q)) = 2 * L k q) (h2 : ∀ k q, 2 * L k q + 2 * L k (ahead k q) = 0)
    (p : V3) :
    ∃ s t : Mix, rhoOf s ≠ rhoOf t ∧ ∀ x : Eff p, worldWeight L p s x = worldWeight L p t x := by
  refine ⟨⟨1, ⟨![((1 : ℚ), (⟨1, 0, 1, 0⟩ : Num4))], mix_plus_ok⟩⟩,
    ⟨1, ⟨![((1 : ℚ), (⟨1, 0, -1, 0⟩ : Num4))], mix_minus_ok⟩⟩, ?_, fun x => ?_⟩
  · rw [rhoOf_plus, rhoOf_minus]
    intro h
    have := congrFun (congrFun h 0) 1
    simp at this
    norm_num at this
  · rw [weight_trace, weight_trace, rhoOf_plus, rhoOf_minus]
    exact weights_along_x _ ((effects_pos L p x).1.1 0 1)
      (APFSib.Invisible.where_twice_the_links_are_invisible_every_off_corner_has_real_part_nought L h1 h2 p x)

theorem effOf_single (L : APFOne.Quarter.LinksQ) (p : V3) (m : Meas) (o : Out p m) (i j : Fin 2) :
    effOf L p ⟨m, {o}⟩ i j = (((1 : ℝ) / (2 : ℝ) ^ ticks m.1 : ℝ) : ℂ) * outer (row L m.1 p o.1.1 o.2) i j := by
  simp [effOf]

theorem nm_nil : NoMake [] := by intro st hst; simp at hst

theorem nm_x : NoMake [.tick 0] := by intro st hst q s h; subst h; simp at hst

theorem nm_four : NoMake [.tick 1, .tick 0, .tick 1, .tick 0] := by
  intro st hst q s h
  subst h
  simp at hst

theorem mem_nil : (⟨0, 0, 0⟩ : V3) ∈ reach {⟨0, 0, 0⟩} [] := by simp [reach]

theorem mem_x : (⟨1, 0, 0⟩ : V3) ∈ reach {⟨0, 0, 0⟩} [.tick 0] := by
  simp [reach, APFPaper6.MarkGrid.ahead, APFPaper6.MarkGrid.behind]

theorem mem_four : (⟨0, 0, 0⟩ : V3) ∈ reach {⟨0, 0, 0⟩} [.tick 1, .tick 0, .tick 1, .tick 0] := by
  simp [reach, APFPaper6.MarkGrid.ahead, APFPaper6.MarkGrid.behind]

theorem c_one : (⟨1, 0⟩ : ℂ) = 1 := Complex.ext rfl rfl

theorem c_zero : (⟨0, 0⟩ : ℂ) = 0 := Complex.ext rfl rfl

theorem c_i : (⟨0, 1⟩ : ℂ) = Complex.I := Complex.ext rfl rfl

/-- With no tick, read at the place on the side with the axis: the corner with the axis. -/
theorem eff_with (L : APFOne.Quarter.LinksQ) :
    effOf L ⟨0, 0, 0⟩ ⟨⟨[], nm_nil⟩, {⟨⟨⟨0, 0, 0⟩, mem_nil⟩, true⟩}⟩ = Matrix.of ![![1, 0], ![0, 0]] := by
  funext i j
  rw [effOf_single]
  fin_cases i <;> fin_cases j <;>
    simp [row, outer, APFOne.Mirror.runThrough, APFPaper6.MarkGrid.onlyAt, cpart, e1, e2, ticks, c_one, c_zero]

/-- With no tick, read on the side against the axis: the corner against the axis. -/
theorem eff_against (L : APFOne.Quarter.LinksQ) :
    effOf L ⟨0, 0, 0⟩ ⟨⟨[], nm_nil⟩, {⟨⟨⟨0, 0, 0⟩, mem_nil⟩, false⟩}⟩ = Matrix.of ![![0, 0], ![0, 1]] := by
  funext i j
  rw [effOf_single]
  fin_cases i <;> fin_cases j <;>
    simp [row, outer, APFOne.Mirror.runThrough, APFPaper6.MarkGrid.onlyAt, cpart, e1, e2, ticks, c_one, c_zero]

theorem tick_from_e1 :
    cpart true (APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks [.tick 0]
      (APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ e1) ⟨1, 0, 0⟩) = 1 := by
  simp only [APFOne.Mirror.runThrough]
  rw [cpart_tick_true]
  simp [APFPaper6.MarkGrid.behind, APFPaper6.MarkGrid.onlyAt, APFOne.TubeForm.tubeFormLinks, cpart, e1, c_one,
    c_zero]

theorem tick_from_e2 :
    cpart true (APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks [.tick 0]
      (APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ e2) ⟨1, 0, 0⟩) = Complex.I := by
  simp only [APFOne.Mirror.runThrough]
  rw [cpart_tick_true]
  simp [APFPaper6.MarkGrid.behind, APFPaper6.MarkGrid.onlyAt, APFOne.TubeForm.tubeFormLinks, cpart, e2, c_one,
    c_zero]

/-- Under the tube form, one tick along the first axis read ahead on the side with the axis: the row one and i. -/
theorem row_one_tick :
    row APFOne.TubeForm.tubeFormLinks [.tick 0] ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ true = ![1, Complex.I] := by
  funext i
  fin_cases i <;> simp [row, tick_from_e1, tick_from_e2]

theorem eff_one_tick :
    effOf APFOne.TubeForm.tubeFormLinks ⟨0, 0, 0⟩ ⟨⟨[.tick 0], nm_x⟩, {⟨⟨⟨1, 0, 0⟩, mem_x⟩, true⟩}⟩ =
      Matrix.of ![![1 / 2, Complex.I / 2], ![-Complex.I / 2, 1 / 2]] := by
  funext i j
  rw [effOf_single]
  simp only [row_one_tick]
  have ht : ticks [APFOne.Mirror.OneStep.tick 0] = 1 := rfl
  rw [ht]
  fin_cases i <;> fin_cases j <;> simp [outer, Complex.conj_I] <;> ring_nf

/-- Under the tube form, the four ticks of row 119's witness read at the origin against the axis: an effect whose
off-corner has real part minus an eighth. -/
theorem eff_four_off_corner :
    (effOf APFOne.TubeForm.tubeFormLinks ⟨0, 0, 0⟩
      ⟨⟨[.tick 1, .tick 0, .tick 1, .tick 0], nm_four⟩, {⟨⟨⟨0, 0, 0⟩, mem_four⟩, false⟩}⟩ 0 1).re = -1 / 8 := by
  rw [effOf_single]
  simp only [outer]
  have ht : ticks [APFOne.Mirror.OneStep.tick 1, .tick 0, .tick 1, .tick 0] = 4 := rfl
  rw [ht, Complex.re_ofReal_mul,
    APFSib.EvenLinks.under_the_tube_form_a_row_read_at_the_origin_has_entries_not_a_quarter_turn_apart]
  norm_num

theorem tr_sub (A B E : Matrix (Fin 2) (Fin 2) ℂ) :
    APFTarget.tr ((A - B) * E) = APFTarget.tr (A * E) - APFTarget.tr (B * E) := by
  rw [tr_two, tr_two, tr_two]
  simp only [Matrix.sub_apply]
  ring

/-- Under the tube form, at the origin, two hermitian matrices that every effect of the bridge weighs alike are
equal: the four effects above already tell them apart. -/
theorem under_the_tube_form_at_the_origin_two_hermitian_matrices_weighed_alike_by_every_effect_are_equal
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (hA : APFTarget.Herm A) (hB : APFTarget.Herm B)
    (h : ∀ x : Eff ⟨0, 0, 0⟩, (APFTarget.tr (A * effOf APFOne.TubeForm.tubeFormLinks ⟨0, 0, 0⟩ x)).re =
      (APFTarget.tr (B * effOf APFOne.TubeForm.tubeFormLinks ⟨0, 0, 0⟩ x)).re) : A = B := by
  have hD : ∀ x : Eff ⟨0, 0, 0⟩,
      (APFTarget.tr ((A - B) * effOf APFOne.TubeForm.tubeFormLinks ⟨0, 0, 0⟩ x)).re = 0 := by
    intro x; rw [tr_sub, Complex.sub_re, h x, sub_self]
  have hH : ∀ i j, (A - B) j i = star ((A - B) i j) := by
    intro i j; simp only [Matrix.sub_apply, star_sub, hA i j, hB i j]
  have h1 := hD ⟨⟨[], nm_nil⟩, {⟨⟨⟨0, 0, 0⟩, mem_nil⟩, true⟩}⟩
  have h2 := hD ⟨⟨[], nm_nil⟩, {⟨⟨⟨0, 0, 0⟩, mem_nil⟩, false⟩}⟩
  have h3 := hD ⟨⟨[.tick 0], nm_x⟩, {⟨⟨⟨1, 0, 0⟩, mem_x⟩, true⟩}⟩
  have h4 := hD ⟨⟨[.tick 1, .tick 0, .tick 1, .tick 0], nm_four⟩, {⟨⟨⟨0, 0, 0⟩, mem_four⟩, false⟩}⟩
  rw [eff_with, tr_two] at h1
  rw [eff_against, tr_two] at h2
  rw [eff_one_tick, tr_two] at h3
  rw [tr_two] at h4
  have hE := (effects_pos APFOne.TubeForm.tubeFormLinks ⟨0, 0, 0⟩
    ⟨⟨[.tick 1, .tick 0, .tick 1, .tick 0], nm_four⟩, {⟨⟨⟨0, 0, 0⟩, mem_four⟩, false⟩}⟩).1.1 0 1
  have he := eff_four_off_corner
  set E := effOf APFOne.TubeForm.tubeFormLinks ⟨0, 0, 0⟩
    ⟨⟨[.tick 1, .tick 0, .tick 1, .tick 0], nm_four⟩, {⟨⟨⟨0, 0, 0⟩, mem_four⟩, false⟩}⟩
  set D := A - B
  have d00 : D 0 0 = 0 := by
    have hh := hH 0 0
    apply Complex.ext
    · simpa using h1
    · have := congrArg Complex.im hh
      simp at this
      rw [Complex.zero_im]
      linarith
  have d11 : D 1 1 = 0 := by
    have hh := hH 1 1
    apply Complex.ext
    · simpa using h2
    · have := congrArg Complex.im hh
      simp at this
      rw [Complex.zero_im]
      linarith
  have d10 := hH 0 1
  have hi : (D 0 1).im = 0 := by
    rw [d00, d11, d10] at h3
    simp [Complex.mul_re] at h3
    linarith
  have hr : (D 0 1).re = 0 := by
    rw [d00, d11, d10, hE] at h4
    simp [Complex.mul_re, he, hi] at h4
    linarith
  have d01 : D 0 1 = 0 := Complex.ext hr hi
  have hD0 : D = 0 := by
    funext i j
    fin_cases i <;> fin_cases j
    · exact d00
    · exact d01
    · show D 1 0 = 0
      rw [d10, d01, star_zero]
    · exact d11
  exact sub_eq_zero.mp hD0

/-- The four effects tell apart hermitian matrices: a hermitian matrix that the first three and any hermitian E with
off-corner of real part minus an eighth all weigh at nought is nought. -/
theorem four_separate_hermitian (M E : Matrix (Fin 2) (Fin 2) ℂ) (hM : ∀ i j, M j i = star (M i j))
    (hE : E 1 0 = star (E 0 1)) (he : (E 0 1).re = -1 / 8)
    (h1 : (APFTarget.tr (M * Matrix.of ![![1, 0], ![0, 0]])).re = 0)
    (h2 : (APFTarget.tr (M * Matrix.of ![![0, 0], ![0, 1]])).re = 0)
    (h3 : (APFTarget.tr (M * Matrix.of ![![1 / 2, Complex.I / 2], ![-Complex.I / 2, 1 / 2]])).re = 0)
    (h4 : (APFTarget.tr (M * E)).re = 0) : M = 0 := by
  rw [tr_two] at h1 h2 h3 h4
  have d00 : M 0 0 = 0 := by
    have := congrArg Complex.im (hM 0 0)
    simp at this
    apply Complex.ext
    · simpa using h1
    · rw [Complex.zero_im]; linarith
  have d11 : M 1 1 = 0 := by
    have := congrArg Complex.im (hM 1 1)
    simp at this
    apply Complex.ext
    · simpa using h2
    · rw [Complex.zero_im]; linarith
  have d10 := hM 0 1
  have hi : (M 0 1).im = 0 := by
    rw [d00, d11, d10] at h3
    simp [Complex.mul_re] at h3
    linarith
  have hr : (M 0 1).re = 0 := by
    rw [d00, d11, d10, hE] at h4
    simp [Complex.mul_re, he, hi] at h4
    linarith
  have d01 : M 0 1 = 0 := Complex.ext hr hi
  funext i j
  fin_cases i <;> fin_cases j
  · exact d00
  · exact d01
  · show M 1 0 = 0
    rw [d10, d01, star_zero]
  · exact d11

/-- The same four tell apart all matrices, by complex weights. -/
theorem four_separate_all (N E : Matrix (Fin 2) (Fin 2) ℂ) (hE : E 1 0 = star (E 0 1)) (he : (E 0 1).re = -1 / 8)
    (h1 : APFTarget.tr (N * Matrix.of ![![1, 0], ![0, 0]]) = 0)
    (h2 : APFTarget.tr (N * Matrix.of ![![0, 0], ![0, 1]]) = 0)
    (h3 : APFTarget.tr (N * Matrix.of ![![1 / 2, Complex.I / 2], ![-Complex.I / 2, 1 / 2]]) = 0)
    (h4 : APFTarget.tr (N * E) = 0) : N = 0 := by
  rw [tr_two] at h1 h2 h3 h4
  simp at h1 h2 h3
  have h10 : N 1 0 = N 0 1 := by
    rw [h1, h2] at h3
    linear_combination (-2 * Complex.I) * h3 + (N 1 0 - N 0 1) * Complex.I_sq
  have hs : E 1 0 + E 0 1 = ((-1 / 4 : ℝ) : ℂ) := by
    rw [hE]
    apply Complex.ext
    · simp [he]; norm_num
    · simp
  have h01 : N 0 1 = 0 := by
    rw [h1, h2, h10] at h4
    have : N 0 1 * (E 1 0 + E 0 1) = 0 := by linear_combination h4
    rw [hs] at this
    have hne : ((-1 / 4 : ℝ) : ℂ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp this).resolve_right hne
  funext i j
  fin_cases i <;> fin_cases j
  · exact h1
  · exact h01
  · show N 1 0 = 0
    rw [h10, h01]
  · exact h2

/-- The weight of a product effect is a weight of the first factor on a contraction by the second. -/
theorem trace_kron (D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (E F : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ i, (D * APFTarget.kron E F) i i =
      APFTarget.tr (Matrix.of (fun a c => APFTarget.tr (Matrix.of (fun b d => D (a, b) (c, d)) * F)) * E) := by
  simp only [Matrix.mul_apply, APFTarget.kron, APFTarget.tr, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.of_apply]
  ring

theorem contraction_hermitian (D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hD : ∀ i j, D j i = star (D i j))
    (F : Matrix (Fin 2) (Fin 2) ℂ) (hF : ∀ i j, F j i = star (F i j)) :
    ∀ i j, (Matrix.of (fun a c => APFTarget.tr (Matrix.of (fun b d => D (a, b) (c, d)) * F)) : Matrix (Fin 2) (Fin 2) ℂ) j i =
      star ((Matrix.of (fun a c => APFTarget.tr (Matrix.of (fun b d => D (a, b) (c, d)) * F)) : Matrix (Fin 2) (Fin 2) ℂ) i j) := by
  intro i j
  simp only [Matrix.of_apply, tr_two, star_add, star_mul]
  rw [hD (i, 0) (j, 0), hD (i, 0) (j, 1), hD (i, 1) (j, 0), hD (i, 1) (j, 1), hF 0 1, hF 1 0]
  simp only [star_star]
  rw [← hF 0 0, ← hF 1 1]
  ring

/-- Under the tube form, at the origin, the kronecker products of two effects of the bridge tell apart every two
hermitian four by four matrices: the composite of two ways there is read whole by products, sixteen numbers from four
and four. -/
theorem under_the_tube_form_at_the_origin_products_of_two_effects_tell_apart_every_two_hermitian_four_by_four_matrices
    (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hA : ∀ i j, A j i = star (A i j))
    (hB : ∀ i j, B j i = star (B i j))
    (h : ∀ x y : Eff ⟨0, 0, 0⟩,
      (∑ i, (A * APFTarget.kron (effOf APFOne.TubeForm.tubeFormLinks ⟨0, 0, 0⟩ x)
        (effOf APFOne.TubeForm.tubeFormLinks ⟨0, 0, 0⟩ y)) i i).re =
      (∑ i, (B * APFTarget.kron (effOf APFOne.TubeForm.tubeFormLinks ⟨0, 0, 0⟩ x)
        (effOf APFOne.TubeForm.tubeFormLinks ⟨0, 0, 0⟩ y)) i i).re) : A = B := by
  set D := A - B with hDdef
  have hD : ∀ i j, D j i = star (D i j) := by
    intro i j; simp only [hDdef, Matrix.sub_apply, star_sub, hA i j, hB i j]
  have hD0 : ∀ x y : Eff ⟨0, 0, 0⟩,
      (∑ i, (D * APFTarget.kron (effOf APFOne.TubeForm.tubeFormLinks ⟨0, 0, 0⟩ x)
        (effOf APFOne.TubeForm.tubeFormLinks ⟨0, 0, 0⟩ y)) i i).re = 0 := by
    intro x y
    have := h x y
    simp only [hDdef, Matrix.sub_mul, Matrix.sub_apply, Finset.sum_sub_distrib, Complex.sub_re]
    linarith
  set E4 := effOf APFOne.TubeForm.tubeFormLinks ⟨0, 0, 0⟩
    ⟨⟨[.tick 1, .tick 0, .tick 1, .tick 0], nm_four⟩, {⟨⟨⟨0, 0, 0⟩, mem_four⟩, false⟩}⟩ with hE4def
  have hE4 : E4 1 0 = star (E4 0 1) := (effects_pos APFOne.TubeForm.tubeFormLinks ⟨0, 0, 0⟩ _).1.1 0 1
  have he4 : (E4 0 1).re = -1 / 8 := eff_four_off_corner
  have hM : ∀ y : Eff ⟨0, 0, 0⟩,
      (Matrix.of (fun a c => APFTarget.tr (Matrix.of (fun b d => D (a, b) (c, d)) *
        effOf APFOne.TubeForm.tubeFormLinks ⟨0, 0, 0⟩ y)) : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    intro y
    have hF := (effects_pos APFOne.TubeForm.tubeFormLinks ⟨0, 0, 0⟩ y).1.1
    apply four_separate_hermitian _ E4 (contraction_hermitian D hD _ hF) hE4 he4
    · have := hD0 ⟨⟨[], nm_nil⟩, {⟨⟨⟨0, 0, 0⟩, mem_nil⟩, true⟩}⟩ y
      rw [trace_kron, eff_with] at this
      exact this
    · have := hD0 ⟨⟨[], nm_nil⟩, {⟨⟨⟨0, 0, 0⟩, mem_nil⟩, false⟩}⟩ y
      rw [trace_kron, eff_against] at this
      exact this
    · have := hD0 ⟨⟨[.tick 0], nm_x⟩, {⟨⟨⟨1, 0, 0⟩, mem_x⟩, true⟩}⟩ y
      rw [trace_kron, eff_one_tick] at this
      exact this
    · have := hD0 ⟨⟨[.tick 1, .tick 0, .tick 1, .tick 0], nm_four⟩, {⟨⟨⟨0, 0, 0⟩, mem_four⟩, false⟩}⟩ y
      rw [trace_kron] at this
      exact this
  have hN : ∀ a c, (Matrix.of (fun b d => D (a, b) (c, d)) : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    intro a c
    apply four_separate_all _ E4 hE4 he4
    · have := congrFun (congrFun (hM ⟨⟨[], nm_nil⟩, {⟨⟨⟨0, 0, 0⟩, mem_nil⟩, true⟩}⟩) a) c
      rw [eff_with] at this
      simpa using this
    · have := congrFun (congrFun (hM ⟨⟨[], nm_nil⟩, {⟨⟨⟨0, 0, 0⟩, mem_nil⟩, false⟩}⟩) a) c
      rw [eff_against] at this
      simpa using this
    · have := congrFun (congrFun (hM ⟨⟨[.tick 0], nm_x⟩, {⟨⟨⟨1, 0, 0⟩, mem_x⟩, true⟩}⟩) a) c
      rw [eff_one_tick] at this
      simpa using this
    · have := congrFun (congrFun (hM ⟨⟨[.tick 1, .tick 0, .tick 1, .tick 0], nm_four⟩,
        {⟨⟨⟨0, 0, 0⟩, mem_four⟩, false⟩}⟩) a) c
      simpa using this
  have hD00 : D = 0 := by
    funext i j
    obtain ⟨a, b⟩ := i
    obtain ⟨c, d⟩ := j
    have := congrFun (congrFun (hN a c) b) d
    simpa using this
  exact sub_eq_zero.mp hD00

/-- Under the tube form, at the origin, two states of the bridge that every effect weighs alike have one matrix. -/
theorem under_the_tube_form_at_the_origin_two_states_weighed_alike_by_every_effect_have_one_matrix (s t : Mix)
    (h : ∀ x : Eff ⟨0, 0, 0⟩, worldWeight APFOne.TubeForm.tubeFormLinks ⟨0, 0, 0⟩ s x =
      worldWeight APFOne.TubeForm.tubeFormLinks ⟨0, 0, 0⟩ t x) : rhoOf s = rhoOf t := by
  apply under_the_tube_form_at_the_origin_two_hermitian_matrices_weighed_alike_by_every_effect_are_equal _ _
    (states_density s).1.1 (states_density t).1.1
  intro x
  rw [← weight_trace, ← weight_trace]
  exact h x

/-- Where twice the links are an invisible pattern, no product of two effects of the bridge weighs the correlation
along the first axis of the sphere: the trace against X ⊗ X is nought. -/
theorem where_twice_the_links_are_invisible_no_product_of_two_effects_weighs_the_correlation_along_x
    (L : APFOne.Quarter.LinksQ)
    (h1 : ∀ k j q, 2 * L k (ahead j (ahead j q)) = 2 * L k q) (h2 : ∀ k q, 2 * L k q + 2 * L k (ahead k q) = 0)
    (p : V3) (x y : Eff p) :
    ∑ i, (Matrix.of (fun i j : Fin 2 × Fin 2 => if i.1 ≠ j.1 ∧ i.2 ≠ j.2 then (1 : ℂ) else 0) *
      APFTarget.kron (effOf L p x) (effOf L p y)) i i = 0 := by
  have hs : ∀ z : Eff p, effOf L p z 1 0 + effOf L p z 0 1 = 0 := by
    intro z
    rw [(effects_pos L p z).1.1 0 1]
    have hre := APFSib.Invisible.where_twice_the_links_are_invisible_every_off_corner_has_real_part_nought L h1 h2 p z
    apply Complex.ext <;> simp [hre]
  have hx := hs x
  have hy := hs y
  simp only [Matrix.mul_apply, APFTarget.kron, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.of_apply]
  simp
  linear_combination (effOf L p y 1 0 + effOf L p y 0 1) * hx

end APFSib.Tomography