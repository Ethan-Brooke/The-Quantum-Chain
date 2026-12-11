/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_a_labelled_tree_with_follow_ons_by_label_sums_them_through_its_leaves_and_a_map_good_from_every_start_of_helper_3_with_the_register_at_a_corner_is_good_between_that_corner
title: A labelled tree with follow-ons by label sums them through its leaves; and a map good from every start
 of helper 3, with the register at a corner, is good between that corner
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 13:09 Pacific: "proceed", to this seat's line on piece c of the plan for item 7.
 This pass's Def (bindL). This seat's labelled trees (lsum_step, fullEff_graft, whose proofs the first two
 follow) and row 256 (corner_proj_diag). The builder's row 232 (resInS, split3, wtF) and the start his pass 332
 uses: helper 3 at w beside the carriers' corner with the register at corner b.
status: PROVED, for all instruments; statements 3 to 6 are of matrices alone. It asks nothing of any world.
statement: in words.
 1. (lsum_step_end) A sum over the leaves of a labelled tree that begins with a step, of a function of each
    leaf's label, map and end, is the sum over the step's branches of the same for each branch's tree, each
    map after the branch map.
 2. (fullEff_bindL) The full effect of a labelled tree with follow-ons by label is the sum, over the tree's
    leaves, of the leaf map's adjoint, the full effect of the follow-on of that leaf's label at its end, and
    the leaf map.
 3. (polar4, polarQ) Four numbers a, and x. If for every pair of numbers w0, w1 the form of a at (w0, w1) is
    at most e times the weight of (w0, w1) from that weight times x, then each a i j is at most 4 e from x
    where i = j, and from nought where not.
 4. (sel_entry, quad_expand) A map between two matrices that each pick one corner per column is the map's
    entry at the corners picked; and the map between a sum of two multiples on each side is the four products.
 5. (start_cols, start_form) Helper 3 at (w0, w1) beside the carriers' corner with the register at corner b is
    w0 times "helper 3 at its first corner" plus w1 times "at its second"; so a map Z between that start has,
    at each pair of the carriers' corners, the form of Z's four entries there at (w0, w1).
 6. (a_map_good_from_every_start_of_helper_3_is_good_between_the_registers_corner) Let Z be a map on the four
    numbers and X a map on the carriers. If for every start w of helper 3, Z between "helper 3 at w, the
    register at corner b" is at most e times the weight of w from that weight times X, entry by entry, then
    Z with the corner b of the register on both sides is at most 4 e from X beside 1 there, entry by entry.
note: 6 passes from one start of helper 3 on both sides, for every start, to two starts together: the hypothesis
 is the form the builder's pass 332 concludes, and the conclusion is the form row 257 asks of a follow-on. The
 4 is what the bound gives, not the least. No lane. No claim that the transfer is forced, that the carrier gap
 is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ALabelledTreeWithALabelledFollowOnSetAtEachOfItsEndsByTheLabelOfThatEnd
import Theorems.Thm_APFSib_an_act_on_one_number_whose_branches_each_leave_a_corner_then_follow_ons_whose_full_effects_from_that_corner_are_near_a_map_that_passes_the_number_has_full_effect_near_that_map

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.LabelTree APFSib.LabelBind
  APFOne.Split

namespace APFSib.LabelBindThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

section Generic

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {B : J → Type} {isem : ∀ s, B s → InstM ι J} {k : ℕ}

theorem lsum_step_end {β : Type} [AddCommMonoid β] (s : J) (b : B s)
    (child : (j : Fin (isem s b).n) → LTreeM B isem k ((isem s b).next j))
    (F : Fin k → Matrix ι ι ℂ → J → β) :
    ∑ l, F (labelOf (LTreeM.step s b child) l) (leafKM (bare (LTreeM.step s b child)) l)
        (leafEndM (bare (LTreeM.step s b child)) l) =
      ∑ j, ∑ l' : Fin (leafNM (bare (child j))),
        F (labelOf (child j) l') (leafKM (bare (child j)) l' * (isem s b).K j) (leafEndM (bare (child j)) l') :=
  (Fintype.sum_equiv (finSigmaFinEquiv (n := fun j => leafNM (bare (child j)))).symm _
    (fun x : (Σ j, Fin (leafNM (bare (child j)))) =>
      F (labelOf (child x.1) x.2) (leafKM (bare (child x.1)) x.2 * (isem s b).K x.1)
        (leafEndM (bare (child x.1)) x.2))
    (fun _ => rfl)).trans (Fintype.sum_sigma _)

/-- **The full effect of a labelled tree with follow-ons by label.** -/
theorem fullEff_bindL {m : ℕ} {s : J} (T : LTreeM B isem m s) (g : Fin m → ∀ s', LTreeM B isem k s')
    (o : Fin k) :
    fullEff (bindL T g) o =
      ∑ l, (leafKM (bare T) l)ᴴ * fullEff (g (labelOf T l) (leafEndM (bare T) l)) o * leafKM (bare T) l := by
  induction T with
  | leaf s a =>
    show fullEff (g a s) o = ∑ _l : Fin 1, (1 : Matrix ι ι ℂ)ᴴ * fullEff (g a s) o * 1
    rw [Fin.sum_univ_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  | step s b child ih =>
    rw [lsum_step_end s b child (fun a K e => Kᴴ * fullEff (g a e) o * K)]
    show ∑ j, ((isem s b).K j)ᴴ * fullEff (bindL (child j) g) o * (isem s b).K j = _
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [ih j, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun l' _ => ?_)
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

end Generic

section Polar

theorem polar4 (a00 a01 a10 a11 : ℂ) (e : ℝ) (h0 : ‖a00‖ ≤ e) (h1 : ‖a11‖ ≤ e)
    (hs : ‖a00 + a01 + a10 + a11‖ ≤ 2 * e)
    (hi : ‖a00 + Complex.I * a01 - Complex.I * a10 + a11‖ ≤ 2 * e) :
    ‖a01‖ ≤ 4 * e ∧ ‖a10‖ ≤ 4 * e := by
  have hu : ‖a01 + a10‖ ≤ 4 * e := by
    have e1 : a01 + a10 = (a00 + a01 + a10 + a11) - a00 - a11 := by ring
    have t1 := norm_sub_le ((a00 + a01 + a10 + a11) - a00) a11
    have t2 := norm_sub_le (a00 + a01 + a10 + a11) a00
    rw [e1]
    linarith
  have hv : ‖a01 - a10‖ ≤ 4 * e := by
    have e1 : Complex.I * (a01 - a10) = (a00 + Complex.I * a01 - Complex.I * a10 + a11) - a00 - a11 := by ring
    have e2 : ‖a01 - a10‖ = ‖Complex.I * (a01 - a10)‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    have t1 := norm_sub_le ((a00 + Complex.I * a01 - Complex.I * a10 + a11) - a00) a11
    have t2 := norm_sub_le (a00 + Complex.I * a01 - Complex.I * a10 + a11) a00
    rw [e2, e1]
    linarith
  have n2 : ∀ z : ℂ, ‖(2 : ℂ) * z‖ = 2 * ‖z‖ := fun z => by simp
  constructor
  · have e1 : (2 : ℂ) * a01 = (a01 + a10) + (a01 - a10) := by ring
    have t := norm_add_le (a01 + a10) (a01 - a10)
    have t' := n2 a01
    rw [e1] at t'
    linarith
  · have e1 : (2 : ℂ) * a10 = (a01 + a10) - (a01 - a10) := by ring
    have t := norm_sub_le (a01 + a10) (a01 - a10)
    have t' := n2 a10
    rw [e1] at t'
    linarith

theorem polarQ (a : Fin 2 → Fin 2 → ℂ) (x : ℂ) (e : ℝ)
    (h : ∀ w0 w1 : ℂ, ‖star w0 * w0 * a 0 0 + star w0 * w1 * a 0 1 + star w1 * w0 * a 1 0 +
        star w1 * w1 * a 1 1 - ((Complex.normSq w0 + Complex.normSq w1 : ℝ) : ℂ) * x‖ ≤
      e * (Complex.normSq w0 + Complex.normSq w1)) (i j : Fin 2) :
    ‖a i j - (if i = j then x else 0)‖ ≤ 4 * e := by
  have h0 : ‖a 0 0 - x‖ ≤ e := by
    have t := h 1 0
    have ev : star (1 : ℂ) * 1 * a 0 0 + star (1 : ℂ) * 0 * a 0 1 + star (0 : ℂ) * 1 * a 1 0 +
        star (0 : ℂ) * 0 * a 1 1 - ((Complex.normSq 1 + Complex.normSq 0 : ℝ) : ℂ) * x = a 0 0 - x := by
      simp
    have hn : Complex.normSq 1 + Complex.normSq 0 = 1 := by simp
    rw [ev, hn] at t
    linarith
  have h1 : ‖a 1 1 - x‖ ≤ e := by
    have t := h 0 1
    have ev : star (0 : ℂ) * 0 * a 0 0 + star (0 : ℂ) * 1 * a 0 1 + star (1 : ℂ) * 0 * a 1 0 +
        star (1 : ℂ) * 1 * a 1 1 - ((Complex.normSq 0 + Complex.normSq 1 : ℝ) : ℂ) * x = a 1 1 - x := by
      simp
    have hn : Complex.normSq 0 + Complex.normSq 1 = 1 := by simp
    rw [ev, hn] at t
    linarith
  have hs : ‖(a 0 0 - x) + a 0 1 + a 1 0 + (a 1 1 - x)‖ ≤ 2 * e := by
    have t := h 1 1
    have ev : star (1 : ℂ) * 1 * a 0 0 + star (1 : ℂ) * 1 * a 0 1 + star (1 : ℂ) * 1 * a 1 0 +
        star (1 : ℂ) * 1 * a 1 1 - ((Complex.normSq 1 + Complex.normSq 1 : ℝ) : ℂ) * x =
        (a 0 0 - x) + a 0 1 + a 1 0 + (a 1 1 - x) := by
      simp only [star_one, one_mul, Complex.normSq_one, Complex.ofReal_add, Complex.ofReal_one]
      ring
    have hn : Complex.normSq 1 + Complex.normSq 1 = 2 := by
      rw [Complex.normSq_one]
      norm_num
    rw [ev, hn] at t
    linarith
  have hi : ‖(a 0 0 - x) + Complex.I * a 0 1 - Complex.I * a 1 0 + (a 1 1 - x)‖ ≤ 2 * e := by
    have t := h 1 Complex.I
    have ev : star (1 : ℂ) * 1 * a 0 0 + star (1 : ℂ) * Complex.I * a 0 1 + star Complex.I * 1 * a 1 0 +
        star Complex.I * Complex.I * a 1 1 -
          ((Complex.normSq 1 + Complex.normSq Complex.I : ℝ) : ℂ) * x =
        (a 0 0 - x) + Complex.I * a 0 1 - Complex.I * a 1 0 + (a 1 1 - x) := by
      have hsI : star Complex.I = -Complex.I := Complex.conj_I
      rw [star_one, hsI, Complex.normSq_one, Complex.normSq_I, Complex.ofReal_add, Complex.ofReal_one]
      linear_combination (-(a 1 1)) * Complex.I_mul_I
    have hn : Complex.normSq 1 + Complex.normSq Complex.I = 2 := by
      rw [Complex.normSq_one, Complex.normSq_I]
      norm_num
    rw [ev, hn] at t
    linarith
  obtain ⟨h01, h10⟩ := polar4 (a 0 0 - x) (a 0 1) (a 1 0) (a 1 1 - x) e h0 h1 hs hi
  have he : 0 ≤ e := le_trans (norm_nonneg _) h0
  fin_cases i <;> fin_cases j
  · simpa using (by linarith : ‖a 0 0 - x‖ ≤ 4 * e)
  · simpa using h01
  · simpa using h10
  · simpa using (by linarith : ‖a 1 1 - x‖ ≤ 4 * e)

theorem sel_entry {C : Type} [Fintype C] [DecidableEq C] (Z : Matrix W4 W4 ℂ) (i1 i2 : C → W4) (c c' : C) :
    ((Matrix.of fun (p : W4) (c : C) => if p = i1 c then (1 : ℂ) else 0)ᴴ * Z *
      (Matrix.of fun (q : W4) (c : C) => if q = i2 c then (1 : ℂ) else 0)) c c' = Z (i1 c) (i2 c') := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, apply_ite (star : ℂ → ℂ)]

theorem quad_expand {C : Type} [Fintype C] (Z : Matrix W4 W4 ℂ) (E0 E1 : Matrix W4 C ℂ) (x y : ℂ) :
    (x • E0 + y • E1)ᴴ * Z * (x • E0 + y • E1) =
      (star x * x) • (E0ᴴ * Z * E0) + (star x * y) • (E0ᴴ * Z * E1) + (star y * x) • (E1ᴴ * Z * E0) +
        (star y * y) • (E1ᴴ * Z * E1) := by
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
  module

theorem start_cols (w0 w1 : ℂ) (b : Fin 2) :
    resInS split3 ![w0, w1] *
        (Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c ∧ x.2 = b then (1 : ℂ) else 0) =
      w0 • (Matrix.of fun (p : W4) (c : Fin 2 × Fin 2) => if p = (c, (b, 0)) then (1 : ℂ) else 0) +
        w1 • (Matrix.of fun (p : W4) (c : Fin 2 × Fin 2) => if p = (c, (b, 1)) then (1 : ℂ) else 0) := by
  ext ⟨pc, pr, ph⟩ c
  have e1 : (resInS split3 ![w0, w1] *
      (Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c ∧ x.2 = b then (1 : ℂ) else 0))
        ((pc, (pr, ph)) : W4) c = ![w0, w1] ph * (if pc = c ∧ pr = b then (1 : ℂ) else 0) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ((pc, pr) : W8)]
    · show (if ((pc, pr) : W8) = (pc, pr) then ![w0, w1] ph else 0) *
        (if pc = c ∧ pr = b then (1 : ℂ) else 0) = _
      rw [if_pos rfl]
    · intro x _ hx
      show (if ((pc, pr) : W8) = x then ![w0, w1] ph else 0) * _ = 0
      rw [if_neg (fun h => hx h.symm), zero_mul]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  rw [e1]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Prod.mk.injEq]
  by_cases h1 : pc = c <;> by_cases h2 : pr = b <;> fin_cases ph <;> simp [h1, h2]

theorem start_form (Z : Matrix W4 W4 ℂ) (b : Fin 2) (w0 w1 : ℂ) (c c' : Fin 2 × Fin 2) :
    ((resInS split3 ![w0, w1] *
          (Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c ∧ x.2 = b then (1 : ℂ) else 0))ᴴ * Z *
        (resInS split3 ![w0, w1] *
          (Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c ∧ x.2 = b then (1 : ℂ) else 0))) c c' =
      star w0 * w0 * Z (c, (b, 0)) (c', (b, 0)) + star w0 * w1 * Z (c, (b, 0)) (c', (b, 1)) +
        star w1 * w0 * Z (c, (b, 1)) (c', (b, 0)) + star w1 * w1 * Z (c, (b, 1)) (c', (b, 1)) := by
  rw [start_cols, quad_expand]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [sel_entry Z (fun c => (c, (b, 0))) (fun c => (c, (b, 0))),
    sel_entry Z (fun c => (c, (b, 0))) (fun c => (c, (b, 1))),
    sel_entry Z (fun c => (c, (b, 1))) (fun c => (c, (b, 0))),
    sel_entry Z (fun c => (c, (b, 1))) (fun c => (c, (b, 1)))]

/-- **A map good from every start of helper 3, with the register at a corner, is good between that corner.** -/
theorem a_map_good_from_every_start_of_helper_3_is_good_between_the_registers_corner (Z : Matrix W4 W4 ℂ)
    (X : M4) (b : Fin 2) (e : ℝ)
    (h : ∀ (w : Fin 2 → ℂ) (c c' : Fin 2 × Fin 2),
      ‖((resInS split3 w *
            (Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c ∧ x.2 = b then (1 : ℂ) else 0))ᴴ * Z *
          (resInS split3 w *
            (Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c ∧ x.2 = b then (1 : ℂ) else 0)) -
        ((wtF w : ℝ) : ℂ) • X) c c'‖ ≤ e * wtF w) (p q : W4) :
    ‖(onWay4 2 (Matrix.single b b (1 : ℂ)) * (Z - APFTarget.kron X (1 : M4)) *
      onWay4 2 (Matrix.single b b (1 : ℂ))) p q‖ ≤ 4 * e := by
  have hq : ∀ (c c' : Fin 2 × Fin 2) (i j : Fin 2),
      ‖Z (c, (b, i)) (c', (b, j)) - (if i = j then X c c' else 0)‖ ≤ 4 * e := by
    intro c c' i j
    refine polarQ (fun i j => Z (c, (b, i)) (c', (b, j))) (X c c') e (fun w0 w1 => ?_) i j
    have t := h ![w0, w1] c c'
    have hwt : wtF ![w0, w1] = Complex.normSq w0 + Complex.normSq w1 := by simp [wtF, Fin.sum_univ_two]
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, start_form, hwt] at t
    exact t
  have he : 0 ≤ 4 * e := le_trans (norm_nonneg _) (hq (0, 0) (0, 0) 0 0)
  obtain ⟨pc, pr, ph⟩ := p
  obtain ⟨qc, qr, qh⟩ := q
  rw [APFSib.ReadResetThm.corner_proj_diag, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have sp : side4 2 ((pc, (pr, ph)) : W4) = pr := rfl
  have sq : side4 2 ((qc, (qr, qh)) : W4) = qr := rfl
  rw [sp, sq]
  by_cases hp : pr = b
  · by_cases hq' : qr = b
    · rw [hp, hq', if_pos rfl, one_mul, mul_one, Matrix.sub_apply]
      have ek : (APFTarget.kron X (1 : M4)) ((pc, (b, ph)) : W4) ((qc, (b, qh)) : W4) =
          if ph = qh then X pc qc else 0 := by
        simp [APFTarget.kron, Matrix.one_apply]
      rw [ek]
      exact hq pc qc ph qh
    · rw [if_neg hq', mul_zero, norm_zero]
      exact he
  · rw [if_neg hp, zero_mul, zero_mul, norm_zero]
    exact he

end Polar

end APFSib.LabelBindThm
