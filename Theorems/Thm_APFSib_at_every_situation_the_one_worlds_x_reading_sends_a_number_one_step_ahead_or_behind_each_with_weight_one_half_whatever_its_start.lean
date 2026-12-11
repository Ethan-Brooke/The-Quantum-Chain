/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_at_every_situation_the_one_worlds_x_reading_sends_a_number_one_step_ahead_or_behind_each_with_weight_one_half_whatever_its_start
title: At every situation the one world's x-reading sends a number one step ahead or one step behind, each with
 weight one half, whatever its start
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 14:18 Pacific: "proceed". The x-reading's raw branch maps (xreadRaw_K, xread_K0 to
 xread_K7), worldXread_eq, readCoin_fit and normSq_scale (this seat's one-world files) and normSq_scale' (the
 builder's pass 297). Asked here for the one world's prep: whether any act or any start of a number can steer where
 the number goes.
status: THEOREMS, from the files named.
statement:
 1. wt_smul, wt_top, wt_bot, para: the weight a 2×2 map leaves from a start; a scalar's square comes out; a map
    with one nonzero row leaves the square of that row against the start; and four rows (a, -b), (a, b), (b, a),
    (b, -a) with |a| = |b| = 1 leave four times the start's weight in all.
 2. xread_ahead_behind_half: where the coin's parts have size one and the scale's square is an eighth, the raw
    x-reading's four branches ending ahead (0, 1, 4, 5) leave half the start's weight, and its four ending behind
    (2, 3, 6, 7) the other half, from every start.
 3. the_x_reading_sends_a_number_ahead_or_behind_each_with_one_half_whatever_its_start: at every situation x of
    the one world, the x-reading is the raw x-reading at x's place, ending ahead or behind along the axis after x's
    context, at the next context and on the same way, each with weight one half from every start.
note: With the quarter word's weights (the builder's quarterRaw_shape: each success a twenty-fourth, each miss a
 forty-eighth, from every start) and its next situations (quarterNext: a success moves one step on each of the two
 axes other than the one after the context, a miss stays), and the gadgets and meetings leaving the place as it is,
 no act and no start of a number makes it more likely to go one way than the other. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_each_branch_of_the_x_reading_is_a_multiple_of_a_row_on_a_unit_axis_so_for_the_one_world_only_prep_is_left_for_KProcessUnitary_on_the_joint

set_option autoImplicit false

open Matrix APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFSib.WorldInst APFSib.WorldJoin APFBridge

namespace APFSib.XFairThm

/-- The weight a map leaves from a start. -/
local notation "wt" => fun (K : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) => ∑ i, Complex.normSq ((K *ᵥ v) i)

theorem normSq_I_pow (n : ℕ) : Complex.normSq (Complex.I ^ n) = 1 := by
  rw [map_pow, Complex.normSq_I, one_pow]

theorem wt_smul (c : ℂ) (K : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    (∑ i, Complex.normSq (((c • K) *ᵥ v) i)) = Complex.normSq c * ∑ i, Complex.normSq ((K *ᵥ v) i) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]

theorem wt_top (x y : ℂ) (v : Fin 2 → ℂ) :
    (∑ i, Complex.normSq ((!![x, y; 0, 0] *ᵥ v) i)) = Complex.normSq (x * v 0 + y * v 1) := by
  simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct]

theorem wt_bot (x y : ℂ) (v : Fin 2 → ℂ) :
    (∑ i, Complex.normSq ((!![0, 0; x, y] *ᵥ v) i)) = Complex.normSq (x * v 0 + y * v 1) := by
  simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct]

theorem para (a b : ℂ) (ha : Complex.normSq a = 1) (hb : Complex.normSq b = 1) (v0 v1 : ℂ) :
    Complex.normSq (a * v0 + -b * v1) + Complex.normSq (a * v0 + b * v1) +
      Complex.normSq (b * v0 + a * v1) + Complex.normSq (b * v0 + -a * v1) =
      4 * (Complex.normSq v0 + Complex.normSq v1) := by
  have e : ∀ x y : ℂ, Complex.normSq (x + -y) + Complex.normSq (x + y) = 2 * (Complex.normSq x + Complex.normSq y) := by
    intro x y
    rw [← sub_eq_add_neg, Complex.normSq_sub, Complex.normSq_add]; ring
  have e1 := e (a * v0) (b * v1)
  have e2 := e (b * v0) (a * v1)
  rw [neg_mul, neg_mul]
  simp only [Complex.normSq_mul, ha, hb, one_mul] at e1 e2
  linarith

theorem normSq_unit2 (m n : ℕ) : Complex.normSq (Complex.I ^ m * Complex.I ^ n) = 1 := by
  rw [Complex.normSq_mul, normSq_I_pow, normSq_I_pow, one_mul]

theorem normSq_unit3 (m n : ℕ) (u : ℂ) (hu : u = Complex.I ∨ u = -Complex.I) :
    Complex.normSq (Complex.I ^ m * Complex.I ^ n * u) = 1 := by
  rcases hu with rfl | rfl <;> simp [Complex.normSq_mul, normSq_I_pow]

/-- **The raw x-reading sends a number ahead with weight one half, whatever its start.** Where the coin's parts have
size one and the scale's square is an eighth, the four branches ending ahead (0, 1, 4 and 5) leave half the start's
weight, and the four ending behind (2, 3, 6 and 7) the other half. -/
theorem xread_ahead_behind_half {S : Type} (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (w : Num4) (r : ℂ)
    (nxt : V3 → S) (ha : Complex.normSq (cpart true w) = 1) (hb : Complex.normSq (cpart false w) = 1)
    (hr : Complex.normSq r = 1 / 8) (v : Fin 2 → ℂ) :
    wt ((xreadRaw k1 l1 k2 l2 p w r nxt).K (0 : Fin 8)) v + wt ((xreadRaw k1 l1 k2 l2 p w r nxt).K (1 : Fin 8)) v +
        wt ((xreadRaw k1 l1 k2 l2 p w r nxt).K (4 : Fin 8)) v + wt ((xreadRaw k1 l1 k2 l2 p w r nxt).K (5 : Fin 8)) v =
      1 / 2 * (Complex.normSq (v 0) + Complex.normSq (v 1)) ∧
    wt ((xreadRaw k1 l1 k2 l2 p w r nxt).K (2 : Fin 8)) v + wt ((xreadRaw k1 l1 k2 l2 p w r nxt).K (3 : Fin 8)) v +
        wt ((xreadRaw k1 l1 k2 l2 p w r nxt).K (6 : Fin 8)) v + wt ((xreadRaw k1 l1 k2 l2 p w r nxt).K (7 : Fin 8)) v =
      1 / 2 * (Complex.normSq (v 0) + Complex.normSq (v 1)) := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := xreadRaw_K k1 k2 l1 l2 p w r nxt
  simp only [e0, e1, e2, e3, e4, e5, e6, e7, xread_K0, xread_K1, xread_K2, xread_K3, xread_K4, xread_K5, xread_K6,
    xread_K7, wt_smul, normSq_unit2, normSq_unit3 _ _ _ (Or.inl rfl), normSq_unit3 _ _ _ (Or.inr rfl), hr, wt_top,
    wt_bot, one_mul]
  have P := para (cpart true w) (cpart false w) ha hb (v 0) (v 1)
  constructor
  · rw [neg_mul] at P ⊢; rw [neg_mul] at P ⊢; linarith
  · rw [neg_mul] at P ⊢; rw [neg_mul] at P ⊢; linarith

/-- **At every situation, the one world's x-reading sends the number one step ahead or one step behind along the
axis after its context, each with weight one half, whatever its start.** The four branches 0, 1, 4 and 5 end at the
place ahead and leave half the start's weight; the four 2, 3, 6 and 7 end at the place behind and leave the other
half. Every branch ends at the next context, on the same way. -/
theorem the_x_reading_sends_a_number_ahead_or_behind_each_with_one_half_whatever_its_start (x : Sit)
    (v : Fin 2 → ℂ) :
    ∃ nxt : V3 → Sit, worldXread x = xreadRaw (x.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (x.2.1 + 1)) (qAxis x.2.1)
        (APFOne.TubeForm.tubeFormLinks (qAxis x.2.1)) x.2.2 (readCoin x.2.1 x.2.2) (scale 8) nxt ∧
      (∀ q, nxt q = (x.1, x.2.1 + 1, q)) ∧
      (∀ j : Fin 8, (xreadRaw (x.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (x.2.1 + 1)) (qAxis x.2.1)
        (APFOne.TubeForm.tubeFormLinks (qAxis x.2.1)) x.2.2 (readCoin x.2.1 x.2.2) (scale 8) nxt).next j =
          if j.val = 0 ∨ j.val = 1 ∨ j.val = 4 ∨ j.val = 5 then (x.1, x.2.1 + 1, ahead (x.2.1 + 1) x.2.2)
          else (x.1, x.2.1 + 1, behind (x.2.1 + 1) x.2.2)) ∧
      wt ((xreadRaw (x.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (x.2.1 + 1)) (qAxis x.2.1)
          (APFOne.TubeForm.tubeFormLinks (qAxis x.2.1)) x.2.2 (readCoin x.2.1 x.2.2) (scale 8) nxt).K (0 : Fin 8)) v +
        wt ((xreadRaw (x.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (x.2.1 + 1)) (qAxis x.2.1)
          (APFOne.TubeForm.tubeFormLinks (qAxis x.2.1)) x.2.2 (readCoin x.2.1 x.2.2) (scale 8) nxt).K (1 : Fin 8)) v +
        wt ((xreadRaw (x.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (x.2.1 + 1)) (qAxis x.2.1)
          (APFOne.TubeForm.tubeFormLinks (qAxis x.2.1)) x.2.2 (readCoin x.2.1 x.2.2) (scale 8) nxt).K (4 : Fin 8)) v +
        wt ((xreadRaw (x.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (x.2.1 + 1)) (qAxis x.2.1)
          (APFOne.TubeForm.tubeFormLinks (qAxis x.2.1)) x.2.2 (readCoin x.2.1 x.2.2) (scale 8) nxt).K (5 : Fin 8)) v =
        1 / 2 * (Complex.normSq (v 0) + Complex.normSq (v 1)) ∧
      wt ((xreadRaw (x.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (x.2.1 + 1)) (qAxis x.2.1)
          (APFOne.TubeForm.tubeFormLinks (qAxis x.2.1)) x.2.2 (readCoin x.2.1 x.2.2) (scale 8) nxt).K (2 : Fin 8)) v +
        wt ((xreadRaw (x.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (x.2.1 + 1)) (qAxis x.2.1)
          (APFOne.TubeForm.tubeFormLinks (qAxis x.2.1)) x.2.2 (readCoin x.2.1 x.2.2) (scale 8) nxt).K (3 : Fin 8)) v +
        wt ((xreadRaw (x.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (x.2.1 + 1)) (qAxis x.2.1)
          (APFOne.TubeForm.tubeFormLinks (qAxis x.2.1)) x.2.2 (readCoin x.2.1 x.2.2) (scale 8) nxt).K (6 : Fin 8)) v +
        wt ((xreadRaw (x.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (x.2.1 + 1)) (qAxis x.2.1)
          (APFOne.TubeForm.tubeFormLinks (qAxis x.2.1)) x.2.2 (readCoin x.2.1 x.2.2) (scale 8) nxt).K (7 : Fin 8)) v =
        1 / 2 * (Complex.normSq (v 0) + Complex.normSq (v 1)) := by
  obtain ⟨hA, hB, -⟩ := readCoin_fit x.2.1 x.2.2
  have hr : Complex.normSq (scale 8) = 1 / 8 := APFOne.QuarterRaw.normSq_scale' 8 (by norm_num)
  have H := xread_ahead_behind_half (x.2.1 + 1) (qAxis x.2.1) (APFOne.TubeForm.tubeFormLinks (x.2.1 + 1))
    (APFOne.TubeForm.tubeFormLinks (qAxis x.2.1)) x.2.2 (readCoin x.2.1 x.2.2) (scale 8)
    (fun q => (x.1, x.2.1 + 1, q)) hA hB hr v
  refine ⟨fun q => (x.1, x.2.1 + 1, q), worldXread_eq x, fun q => rfl, fun j => ?_, H.1, H.2⟩
  fin_cases j <;> rfl

end APFSib.XFairThm
