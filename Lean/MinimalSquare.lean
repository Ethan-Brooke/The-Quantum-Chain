/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import SimpleDirect
import Mathlib.Tactic.Linarith

/-!
**The square is forced,** on the small page, in bits. Said of pairs of bits, a turn and movers.
Say that something is counted of a heap, whatever it is. Three things are asked of the count. Then it is the heap scored against itself, but for the unit.
-/

set_option autoImplicit false

open Matrix Complex
open scoped ComplexOrder

namespace Minimal

open Simple (Bits turn Step steps score self done zs z val Ms Joined)

variable {n : ℕ}

/-- two heaps scored against one another: every one of the first with every one of the second -/
def cross2 (E H : List (Bits n)) : ℤ := (E.map fun e => (H.map fun x => score e x).sum).sum

theorem cross_self (H : List (Bits n)) : cross2 H H = self H := rfl

theorem cross_is (E H : List (Bits n)) : (cross2 E H : ℝ) = (star (zs E) ⬝ᵥ zs H).re / 2 := by
  have one : ∀ e, ((H.map fun x => score e x).sum : ℝ) = (star (z e) ⬝ᵥ zs H).re / 2 := fun e => by
    induction H with
    | nil => simp [zs]
    | cons x H ih => rw [List.map_cons, List.sum_cons, Simple.zs_cons, dotProduct_add, add_re, Int.cast_add, ih, Simple.score_is]; ring
  induction E with
  | nil => simp [cross2, zs]
  | cons e E ih =>
    have : cross2 (e :: E) H = (H.map fun x => score e x).sum + cross2 E H := by simp [cross2]
    rw [this, Simple.zs_cons, star_add, add_dotProduct, add_re, Int.cast_add, ih, one]; ring

theorem cross_comm (E H : List (Bits n)) : cross2 E H = cross2 H E := by
  have : (cross2 E H : ℝ) = cross2 H E := by
    rw [cross_is, cross_is]; congr 1
    simp only [dotProduct, re_sum]; exact Finset.sum_congr rfl fun r _ => by simp [mul_comm]
  exact_mod_cast this

variable {m : ℕ → ℕ} (σ : ∀ n, Fin (m n) → Equiv.Perm (Fin n))

/-- **runs merged that keep the table of scores,** each `c * c` times over -/
def KeepsTheTable (S : List (List (Step n (m n)))) (c : ℕ) : Prop := ∀ E H : List (Bits n), cross2 (done (σ n) S E) (done (σ n) S H) = c * c * cross2 E H

/-- one heap reads, against every test, as `c` copies of another -/
def ReadsAs (c : ℕ) (H G : List (Bits n)) : Prop := ∀ E : List (Bits n), cross2 E H = c * cross2 E G

/-- what a heap shows at ring `r` alone -/
def atRing (r : Fin n) (H : List (Bits n)) : List (Bits 1) := H.map fun x _ => x r

theorem atRing_num (r : Fin n) (H : List (Bits n)) : zs (atRing r H) 0 = zs H r := by
  induction H with
  | nil => simp [atRing, zs]
  | cons x H ih => rw [atRing, List.map_cons, Simple.zs_cons, Simple.zs_cons, Pi.add_apply, Pi.add_apply]; exact congrArg₂ _ rfl ih

/-- runs merged that leave ring `r` as it reads, `c` times over, whatever the heap -/
def Leaves (S : List (List (Step n (m n)))) (c : ℕ) (r : Fin n) : Prop := ∀ H : List (Bits n), ReadsAs c (atRing r (done (σ n) S H)) (atRing r H)

/-- **What is asked of a count.** `Q` gives a number to every heap, on any number of rings.
`keeps`: runs that make no record, and keep the table of scores, do not change it.
`look`: ask which ring, and keep the record. The parts come to the whole.
`nothing`: no ways count for nothing -/
structure Counts (Q : ∀ n : ℕ, List (Bits n) → ℝ) : Prop where
  keeps : ∀ n (S : List (List (Step n (m n)))) (c : ℕ) (H G : List (Bits n)), 1 ≤ c → KeepsTheTable σ S c → ReadsAs c (done (σ n) S H) G → Q n H = Q n G
  look : ∀ n (H : List (Bits n)), Q n H = ∑ r, Q 1 (atRing r H)
  nothing : Q 1 [] = 0

/-! ### Heaps of one size are carried into one another -/

theorem whole (H : List (Bits n)) (r : Fin n) : ∃ g : GaussianInt, zs H r = g := by
  induction H with
  | nil => exact ⟨0, by simp [zs]⟩
  | cons x H ih =>
    obtain ⟨g, hg⟩ := ih
    have : ∃ k : GaussianInt, z x r = k := by
      rcases h : x r with ⟨a, b⟩
      refine ⟨⟨if a then 1 else -1, if b then 1 else -1⟩, ?_⟩
      cases a <;> cases b <;> simp [z, h, GaussianInt.toComplex_def]
    obtain ⟨k, hk⟩ := this
    exact ⟨k + g, by rw [Simple.zs_cons, Pi.add_apply, hk, hg]; simp⟩

theorem size_c (v : Fin n → ℂ) : star v ⬝ᵥ v = (((star v ⬝ᵥ v).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [dotProduct, mul_comm])

/-- **two heaps with the same score against themselves are carried into one another** by runs merged that keep the table. And every ring where the two have one number is left as it was -/
theorem carried (hσ : Joined (σ n)) (F G : List (Bits n)) (e : self F = self G) : ∃ (S : List (List (Step n (m n)))) (c : ℕ), 1 ≤ c ∧ KeepsTheTable σ S c ∧ ReadsAs c (done (σ n) S F) G ∧ ∀ t, zs F t = zs G t → Leaves σ S c t := by
  -- a matrix that does it is enough
  have enough : ∀ (S : List (List (Step n (m n)))) (c : ℕ), 1 ≤ c → (Ms (σ n) S)ᴴ * Ms (σ n) S = ((c : ℂ) * c) • 1 → Ms (σ n) S *ᵥ zs F = (c : ℂ) • zs G →
      (∀ t, zs F t = zs G t → ∀ v, (Ms (σ n) S *ᵥ v) t = c * v t) → ∃ (S : List (List (Step n (m n)))) (c : ℕ), 1 ≤ c ∧ KeepsTheTable σ S c ∧ ReadsAs c (done (σ n) S F) G ∧ ∀ t, zs F t = zs G t → Leaves σ S c t := by
    intro S c hc h1 h2 h3
    refine ⟨S, c, hc, fun E H => ?_, fun E => ?_, fun t ht H E => ?_⟩
    · have : (cross2 (done (σ n) S E) (done (σ n) S H) : ℝ) = c * c * cross2 E H := by
        rw [cross_is, cross_is, Simple.done_is, Simple.done_is, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h1, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
          show (c : ℂ) * c = ((c * c : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]; ring
      exact_mod_cast this
    · have : (cross2 E (done (σ n) S F) : ℝ) = c * cross2 E G := by
        rw [cross_is, cross_is, Simple.done_is, h2, dotProduct_smul, smul_eq_mul, show (c : ℂ) = ((c : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]; ring
      exact_mod_cast this
    · have : (cross2 E (atRing t (done (σ n) S H)) : ℝ) = c * cross2 E (atRing t H) := by
        have e : zs (atRing t (done (σ n) S H)) = (c : ℂ) • zs (atRing t H) := by
          funext a; rw [Subsingleton.elim a 0, atRing_num, Simple.done_is, h3 t ht, Pi.smul_apply, atRing_num, smul_eq_mul]
        rw [cross_is, cross_is, e, dotProduct_smul, smul_eq_mul, show (c : ℂ) = ((c : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]; ring
      exact_mod_cast this
  choose a ha using whole F
  choose b hb using whole G
  have long : star (zs F) ⬝ᵥ zs F = star (zs G) ⬝ᵥ zs G := by
    rw [size_c, size_c (zs G)]
    have := congrArg (Int.cast (R := ℝ)) e
    rw [Simple.self_is, Simple.self_is] at this; congr 1; linarith
  by_cases same : zs F = zs G
  · exact enough [[]] 1 le_rfl (by simp [Ms, Simple.M]) (by simp [Ms, Simple.M, same]) (by simp [Ms, Simple.M])
  let w : Fin n → GaussianInt := fun r => a r - b r
  let d : GaussianInt := ∑ r, star (w r) * a r
  let B : Matrix (Fin n) (Fin n) GaussianInt := (d.norm : GaussianInt) • 1 - star d • vecMulVec w (star w)
  let u : Fin n → ℂ := zs F - zs G
  have hu : ∀ r, u r = w r := fun r => by simp only [u, w, Pi.sub_apply, ha, hb, map_sub]
  have hd : (d : ℂ) = star u ⬝ᵥ zs F := by
    simp only [d, map_sum, map_mul, dotProduct, GaussianInt.toComplex_star, Pi.star_apply, hu, ha]; rfl
  have dn : ((d.norm.toNat : ℕ) : ℤ) = d.norm := Int.toNat_of_nonneg (GaussianInt.norm_nonneg d)
  have hN : (d : ℂ) * star (d : ℂ) = ((d.norm.toNat : ℕ) : ℂ) := by
    rw [star_def, Complex.mul_conj, ← GaussianInt.intCast_real_norm]; exact_mod_cast congrArg (Int.cast (R := ℂ)) dn.symm
  have hB : B.map GaussianInt.toComplex = ((d : ℂ) * star (d : ℂ)) • 1 - star (d : ℂ) • vecMulVec u (star u) := by
    have nn : ((d.norm : GaussianInt) : ℂ) = d * star (d : ℂ) := by
      rw [hN, map_intCast]; exact_mod_cast congrArg (Int.cast (R := ℂ)) dn.symm
    ext r c
    simp only [B, map_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul, map_sub, map_mul, GaussianInt.toComplex_star, hu, nn]
    by_cases h : r = c <;> simp [one_apply, h]
  have uu : star u ⬝ᵥ u = d + star (d : ℂ) := by
    have h1 : star (star u ⬝ᵥ zs F) = star (zs F) ⬝ᵥ u := by simp [dotProduct, mul_comm]
    rw [hd, h1]
    simp only [u, star_sub, sub_dotProduct, dotProduct_sub, long]; ring
  have d0 : (d : ℂ) ≠ 0 := fun h => by
    rw [h, star_zero, add_zero] at uu
    have : u = 0 := (Simple.size_zero u).mp (by rw [uu, zero_re])
    exact same (sub_eq_zero.mp this)
  have N0 : 1 ≤ d.norm.toNat := Nat.one_le_iff_ne_zero.mpr fun h => by
    rw [h, Nat.cast_zero] at hN
    exact (mul_ne_zero d0 (star_ne_zero.mpr d0)) hN
  obtain ⟨S, hS⟩ := Simple.twice hσ B
  refine enough S (2 * d.norm.toNat) (by omega) ?_ ?_ fun t ht v => ?_
  · have P2 : vecMulVec u (star u) * vecMulVec u (star u) = (d + star (d : ℂ)) • vecMulVec u (star u) := by
      rw [vecMulVec_mul_vecMulVec, uu]; ext r c; simp [vecMulVec_apply]; ring
    have Ph : (vecMulVec u (star u))ᴴ = vecMulVec u (star u) := by ext r c; simp [vecMulVec_apply, mul_comm]
    rw [hS, hB, conjTranspose_smul, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, conjTranspose_one, Ph, star_star, smul_mul_smul_comm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, P2, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    push_cast; rw [← hN]
    ext r c
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_mul', star_star, star_ofNat]; ring
  · rw [hS, hB, smul_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, ← hd]
    push_cast; rw [← hN]
    funext r
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, u]; ring
  · have u0 : u t = 0 := by simp only [u, Pi.sub_apply, ht, sub_self]
    rw [hS, hB, smul_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec]
    push_cast; rw [← hN]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, u0]; ring

namespace Counts
variable {σ} {Q : ∀ n : ℕ, List (Bits n) → ℝ} (h : Counts σ Q) (hσ : ∀ n, Joined (σ n))
include h hσ

/-- heaps with one score against themselves count alike -/
theorem same_size (F G : List (Bits n)) (e : self F = self G) : Q n F = Q n G := by
  obtain ⟨S, c, hc, h1, h2, -⟩ := carried σ (hσ n) F G e
  exact h.keeps n S c F G hc h1 h2

end Counts

/-! ### One heap on one ring, laid out on many -/

/-- a heap of one ring, the same on `k` rings -/
def onAll (k : ℕ) (P : List (Bits 1)) : List (Bits k) := P.map fun x _ => x 0
/-- two for each. One is the same on every ring. The other is turned once at the first ring, and twice at the rest -/
def tilt (k : ℕ) (P : List (Bits 1)) : List (Bits k) := P.flatMap fun x => [fun _ => x 0, fun r => if (r : ℕ) = 0 then turn (x 0) else turn (turn (x 0))]

theorem onAll_num (k : ℕ) (P : List (Bits 1)) (r : Fin k) : zs (onAll k P) r = zs P 0 := by
  induction P with
  | nil => simp [onAll, zs]
  | cons x P ih => rw [onAll, List.map_cons, Simple.zs_cons, Simple.zs_cons, Pi.add_apply, Pi.add_apply]; exact congrArg₂ _ rfl ih

theorem tilt_num (k : ℕ) (P : List (Bits 1)) (r : Fin k) : zs (tilt k P) r = if (r : ℕ) = 0 then (1 + I) * zs P 0 else 0 := by
  induction P with
  | nil => simp [tilt, zs]
  | cons x P ih =>
    have e : tilt k (x :: P) = (fun _ => x 0) :: (fun r : Fin k => if (r : ℕ) = 0 then turn (x 0) else turn (turn (x 0))) :: tilt k P := rfl
    have t : ∀ p, val (turn p) = I * val p := Simple.val_turn
    have zx : ∀ y : Bits k, z y r = val (y r) := fun _ => rfl
    have zx1 : z x 0 = val (x 0) := rfl
    rw [e, Simple.zs_cons, Simple.zs_cons, Simple.zs_cons, Pi.add_apply, Pi.add_apply, Pi.add_apply, ih, zx, zx, zx1]
    by_cases h : (r : ℕ) = 0
    · simp only [h, if_true, t]; ring
    · simp only [h, if_false, t]; rw [← mul_assoc, I_mul_I]; ring

theorem self_sum (H : List (Bits n)) : (self H : ℝ) = (∑ r, normSq (zs H r)) / 2 := by rw [Simple.self_is, Simple.size_nonneg]
theorem self_onAll (k : ℕ) (P : List (Bits 1)) : self (onAll k P) = k * self P := by
  have : (self (onAll k P) : ℝ) = k * self P := by rw [self_sum, self_sum]; simp [onAll_num]; ring
  exact_mod_cast this
theorem self_tilt (k : ℕ) (hk : 1 ≤ k) (P : List (Bits 1)) : self (tilt k P) = 2 * self P := by
  have : (self (tilt k P) : ℝ) = 2 * self P := by
    have two : normSq (1 + I) = 2 := by norm_num [normSq_apply]
    rw [self_sum, self_sum, Finset.sum_eq_single (⟨0, hk⟩ : Fin k) (fun r _ hr => by rw [tilt_num, if_neg fun h => hr (Fin.ext h)]; simp) (by simp), tilt_num, if_pos rfl, normSq_mul, two, Fin.sum_univ_one]; ring
  exact_mod_cast this
theorem atRing_onAll (k : ℕ) (P : List (Bits 1)) (r : Fin k) : atRing r (onAll k P) = P := by
  rw [atRing, onAll, List.map_map]; conv_rhs => rw [← List.map_id P]
  refine List.map_congr_left fun x _ => ?_
  funext a; rw [Subsingleton.elim a 0]; rfl
/-- one way on one ring -/
def one : List (Bits 1) := [fun _ => (false, false)]
theorem self_one : self one = 1 := by decide

namespace Counts
variable {σ} {Q : ∀ n : ℕ, List (Bits n) → ℝ} (h : Counts σ Q) (hσ : ∀ n, Joined (σ n))
include h

theorem on_all (k : ℕ) (P : List (Bits 1)) : Q k (onAll k P) = k * Q 1 P := by rw [h.look]; simp [atRing_onAll]

include hσ
theorem on_tilt (k : ℕ) (hk : 1 ≤ k) (P : List (Bits 1)) : Q k (tilt k P) = Q 1 (tilt 1 P) := by
  have num1 : ∀ F G : List (Bits 1), zs F 0 = zs G 0 → self F = self G := fun F G e => by
    have : (self F : ℝ) = self G := by rw [self_sum, self_sum, Fin.sum_univ_one, Fin.sum_univ_one, e]
    exact_mod_cast this
  rw [h.look, Finset.sum_eq_single (⟨0, hk⟩ : Fin k) (fun r _ hr => ?_) (by simp)]
  · refine h.same_size hσ _ _ (num1 _ _ ?_)
    rw [atRing_num, tilt_num, tilt_num, if_pos rfl]; exact (if_pos rfl).symm
  · rw [← h.nothing]
    refine h.same_size hσ _ _ (num1 _ _ ?_)
    rw [atRing_num, tilt_num, if_neg fun e => hr (Fin.ext e)]; simp [zs]

theorem on_one_ring (P : List (Bits 1)) : Q 1 P = Q 1 one * self P := by
  have twice : ∀ P, 2 * Q 1 P = Q 1 (tilt 1 P) := fun P => by
    rw [← h.on_tilt hσ 2 (by norm_num), ← h.same_size hσ (onAll 2 P) _ (by rw [self_onAll, self_tilt 2 (by norm_num)]; rfl), h.on_all]; norm_num
  have nn : 0 ≤ self P := by
    have : (0 : ℝ) ≤ self P := by rw [self_sum]; exact div_nonneg (Finset.sum_nonneg fun _ _ => normSq_nonneg _) (by norm_num)
    exact_mod_cast this
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le nn
  rcases Nat.eq_zero_or_pos k with z | z
  · rw [hk, z, h.same_size hσ P [] (by rw [hk, z]; rfl), h.nothing]; simp
  · have a := h.on_tilt hσ k z P
    rw [h.same_size hσ (tilt k P) (onAll k (tilt 1 one)) (by rw [self_tilt k z, self_onAll, self_tilt 1 le_rfl, self_one, hk]; ring), h.on_all, ← twice, ← twice] at a
    rw [hk]; push_cast; linarith

end Counts

/-- **The square is forced.** Whatever is counted of a heap, if it keeps the three conditions, it is the heap scored against itself, times what one way on one ring counts for. The movers need only join the places -/
theorem the_square_is_forced (hσ : ∀ n, Joined (σ n)) (Q : ∀ n : ℕ, List (Bits n) → ℝ) (h : Counts σ Q) (H : List (Bits n)) : Q n H = Q 1 one * self H := by
  rw [h.look, self_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [h.on_one_ring hσ, self_sum, Fin.sum_univ_one, atRing_num]

/-- and a heap scored against itself is such a count -/
theorem the_score_counts : Counts σ fun _ H => (self H : ℝ) where
  keeps n S c H G hc h1 h2 := by
    have a := h1 H H
    rw [h2, cross_comm, h2, cross_self, cross_self] at a
    have c0 : (c : ℤ) * c ≠ 0 := by have : (c : ℤ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
                                    exact mul_ne_zero this this
    have : (c : ℤ) * c * self G = c * c * self H := by rw [← a]; ring
    exact_mod_cast (mul_left_cancel₀ c0 this).symm
  look n H := by
    simp only [self_sum]; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ => by rw [Fin.sum_univ_one, atRing_num]
  nothing := by simp [self]

/-- **so every share is forced.** Put any such count in the place of the score in a share, and the share is the same, so long as one way counts for something -/
theorem any_count_gives_the_share (hσ : ∀ n, Joined (σ n)) (Q : ∀ n : ℕ, List (Bits n) → ℝ) (h : Counts σ Q) (h1 : Q 1 one ≠ 0) (N : ℕ) (E : List (List (List (Step n (m n))))) (F : List (List (Bits n))) :
    (E.map fun S => (F.map fun H => Q n (done (σ n) S H)).sum).sum / (N * (F.map (Q n)).sum) = Simple.share (σ n) N E F := by
  have f : ∀ H : List (Bits n), Q n H = Q 1 one * self H := the_square_is_forced σ hσ Q h
  have s1 : ∀ (G : List (Bits n) → List (Bits n)), (F.map fun H => Q n (G H)).sum = Q 1 one * ((F.map fun H => self (G H)).sum : ℤ) := fun G => by
    induction F with
    | nil => simp
    | cons H F ih => rw [List.map_cons, List.sum_cons, ih, f, List.map_cons, List.sum_cons]; push_cast; ring
  have s2 : (E.map fun S => (F.map fun H => Q n (done (σ n) S H)).sum).sum = Q 1 one * ((E.map fun S => (F.map fun H => self (done (σ n) S H)).sum).sum : ℤ) := by
    induction E with
    | nil => simp
    | cons S E ih => rw [List.map_cons, List.sum_cons, ih, s1, List.map_cons, List.sum_cons]; push_cast; ring
  have s3 : (F.map (Q n)).sum = Q 1 one * ((F.map self).sum : ℤ) := s1 fun H => H
  rw [s2, s3, Simple.share, mul_left_comm, mul_div_mul_left _ _ h1]

/-! ### Each of the first two is needed -/

/-- without the look it is not forced: the score times itself keeps the others -/
theorem without_the_look : ∃ Q : ∀ n : ℕ, List (Bits n) → ℝ, (∀ n (S : List (List (Step n (m n)))) (c : ℕ) (H G : List (Bits n)), 1 ≤ c → KeepsTheTable σ S c → ReadsAs c (done (σ n) S H) G → Q n H = Q n G) ∧
    Q 1 [] = 0 ∧ ¬ ∃ k : ℝ, ∀ n H, Q n H = k * self H := by
  refine ⟨fun _ H => (self H : ℝ) ^ 2, fun n S c H G a b d => congrArg (· ^ 2) ((the_score_counts σ).keeps n S c H G a b d), by simp [self], ?_⟩
  rintro ⟨k, hk⟩
  have a := hk 1 one; have b := hk 1 (one ++ one)
  have e : self (one ++ one) = 4 := by decide
  simp only [self_one, e] at a b; norm_num at a b; linarith

/-- without the runs it is not forced: each ring's score times itself keeps the others -/
theorem without_the_runs : ∃ Q : ∀ n : ℕ, List (Bits n) → ℝ, (∀ n (H : List (Bits n)), Q n H = ∑ r, Q 1 (atRing r H)) ∧ Q 1 [] = 0 ∧ ¬ ∃ k : ℝ, ∀ n H, Q n H = k * self H := by
  have at1 : ∀ H : List (Bits 1), atRing 0 H = H := fun H => by
    rw [atRing]; conv_rhs => rw [← List.map_id H]
    exact List.map_congr_left fun x _ => funext fun a => by rw [Subsingleton.elim a 0]; rfl
  refine ⟨fun n H => ∑ r, (self (atRing r H) : ℝ) ^ 2, fun n H => Finset.sum_congr rfl fun r _ => by show _ = ∑ q, (self (atRing q (atRing r H)) : ℝ) ^ 2; rw [Fin.sum_univ_one, at1], by simp [atRing, self], ?_⟩
  rintro ⟨k, hk⟩
  have a := hk 1 one; have b := hk 1 (one ++ one)
  have e : self (one ++ one) = 4 := by decide
  simp only [Fin.sum_univ_one, at1, self_one, e] at a b; norm_num at a b; linarith

end Minimal
#print axioms Minimal.the_square_is_forced
#print axioms Minimal.the_score_counts
#print axioms Minimal.any_count_gives_the_share
#print axioms Minimal.without_the_look
#print axioms Minimal.without_the_runs
