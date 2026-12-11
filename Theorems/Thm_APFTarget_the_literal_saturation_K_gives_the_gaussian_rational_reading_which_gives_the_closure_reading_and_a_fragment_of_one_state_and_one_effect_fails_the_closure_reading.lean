/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFTarget_the_literal_saturation_K_gives_the_gaussian_rational_reading_which_gives_the_closure_reading_and_a_fragment_of_one_state_and_one_effect_fails_the_closure_reading
title: The literal KSaturation gives the Gaussian-rational reading, which gives the closure reading, so the strong target gives the strong target held to the closure reading; the full finite quantum model meets both readings; and the fragment of one state and one effect fails both
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 13:36 Pacific: "Proceed as advised", to this seat's advice of 13:13: type
 both readings as named Ks, prove the Gaussian-rational reading gives the closure reading, and hold the far end to the
 closure reading. Sib's MATCHED_READING of 13:03, section 4. Pass 277 (row 104): the target, the full model and the
 fragment of one state and one effect.
status: Every statement is about the SUPPLIED target of row 104 and the two readings typed beside this file. Nothing is
 derived from the inputs. No world of APF is shown to meet either reading.
statement: in words.
 1. A hermitian matrix whose entries are near, by d in real and imaginary part, to those of a matrix N with
    re(v* N v) at least c times the squared length of v for every v, is positive when 2 n d is at most c.
 2. Every hermitian matrix is approached, as near as one likes, by a hermitian matrix with Gaussian-rational entries.
 3. Every positive contraction, every density matrix, and every finite family of positive contractions summing to
    one, is approached, as near as one likes, by one of the same kind with Gaussian-rational entries; the family's
    sum is exactly one.
 4. The literal KSaturation gives the Gaussian-rational reading, which gives the closure reading.
 5. The full finite quantum model of every rank meets both readings.
 6. The fragment of one state and one effect fails the closure reading, and so the Gaussian-rational reading.
 7. The strong target gives the strong target held to the closure reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFTarget_TwoReadingsOfSaturationTheClosureReadingAndTheGaussianRationalReadingAndTheStrongTargetHeldToTheClosureReading
import Theorems.Thm_APFTarget_the_full_finite_quantum_model_meets_the_sound_target_and_the_saturation_K_and_a_fragment_of_one_state_and_one_effect_meets_the_sound_target_and_not_the_saturation_K
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace APFTarget

theorem term_bound (a d b : ℂ) (δ : ℝ) (hr : |d.re| ≤ δ) (hi : |d.im| ≤ δ) :
    |(star a * d * b).re| ≤ δ * (Complex.normSq a + Complex.normSq b) := by
  have hX : |a.re * b.re + a.im * b.im| ≤ (Complex.normSq a + Complex.normSq b) / 2 := by
    rw [abs_le]
    simp only [Complex.normSq_apply]
    constructor <;> nlinarith [sq_nonneg (a.re + b.re), sq_nonneg (a.im + b.im), sq_nonneg (a.re - b.re),
      sq_nonneg (a.im - b.im)]
  have hY : |a.re * b.im - a.im * b.re| ≤ (Complex.normSq a + Complex.normSq b) / 2 := by
    rw [abs_le]
    simp only [Complex.normSq_apply]
    constructor <;> nlinarith [sq_nonneg (a.re - b.im), sq_nonneg (a.im + b.re), sq_nonneg (a.re + b.im),
      sq_nonneg (a.im - b.re)]
  have e : (star a * d * b).re = d.re * (a.re * b.re + a.im * b.im) - d.im * (a.re * b.im - a.im * b.re) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [e]
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) hr
  have h1 : |d.re * (a.re * b.re + a.im * b.im)| ≤ δ * ((Complex.normSq a + Complex.normSq b) / 2) := by
    rw [abs_mul]; exact mul_le_mul hr hX (abs_nonneg _) hδ
  have h2 : |d.im * (a.re * b.im - a.im * b.re)| ≤ δ * ((Complex.normSq a + Complex.normSq b) / 2) := by
    rw [abs_mul]; exact mul_le_mul hi hY (abs_nonneg _) hδ
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

theorem form_re {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    (∑ i, ∑ j, star (v i) * M i j * v j).re = ∑ i, ∑ j, (star (v i) * M i j * v j).re := by
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl (fun i _ => Complex.re_sum _ _)

theorem pos_of_near {n : ℕ} (R N : Matrix (Fin n) (Fin n) ℂ) (δ c : ℝ) (hR : Herm R)
    (hnear : ∀ i j, |(R i j - N i j).re| ≤ δ ∧ |(R i j - N i j).im| ≤ δ)
    (hN : ∀ v : Fin n → ℂ, c * ∑ i, Complex.normSq (v i) ≤ (∑ i, ∑ j, star (v i) * N i j * v j).re)
    (hc : 2 * (n : ℝ) * δ ≤ c) : Pos R := by
  refine ⟨hR, fun v => ?_⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) (hnear ⟨0, hn⟩ ⟨0, hn⟩).1
  have hS : 0 ≤ ∑ i, Complex.normSq (v i) := Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)
  have key : ∀ i j, (star (v i) * N i j * v j).re - δ * (Complex.normSq (v i) + Complex.normSq (v j)) ≤
      (star (v i) * R i j * v j).re := by
    intro i j
    have h := term_bound (v i) (R i j - N i j) (v j) δ (hnear i j).1 (hnear i j).2
    rw [show star (v i) * R i j * v j = star (v i) * N i j * v j + star (v i) * (R i j - N i j) * v j by ring,
      Complex.add_re]
    linarith [neg_abs_le ((star (v i) * (R i j - N i j) * v j).re)]
  have hsum : ∑ i, ∑ j, ((star (v i) * N i j * v j).re - δ * (Complex.normSq (v i) + Complex.normSq (v j))) ≤
      ∑ i, ∑ j, (star (v i) * R i j * v j).re :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => key i j))
  have hδsum : ∑ i : Fin n, ∑ j : Fin n, δ * (Complex.normSq (v i) + Complex.normSq (v j)) =
      2 * (n : ℝ) * δ * ∑ i, Complex.normSq (v i) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  simp only [Finset.sum_sub_distrib] at hsum
  rw [hδsum, ← form_re, ← form_re] at hsum
  rw [form_re] at hsum ⊢
  rw [← form_re] at hsum ⊢
  have := hN v
  nlinarith [mul_le_mul_of_nonneg_right hc hS]


theorem rat_near (x δ : ℝ) (hδ : 0 < δ) : ∃ q : ℚ, |(q : ℝ) - x| < δ := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show x - δ < x + δ by linarith)
  exact ⟨q, abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩⟩

theorem herm_rat_near {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) (hN : Herm N) (δ : ℝ) (hδ : 0 < δ) :
    ∃ R : Matrix (Fin n) (Fin n) ℂ, Herm R ∧ GaussRat R ∧
      ∀ i j, |(R i j - N i j).re| < δ ∧ |(R i j - N i j).im| < δ := by
  have h1 : ∀ i j : Fin n, ∃ p q : ℚ, |(p : ℝ) - (N i j).re| < δ ∧ |(q : ℝ) - (N i j).im| < δ := by
    intro i j
    obtain ⟨p, hp⟩ := rat_near (N i j).re δ hδ
    obtain ⟨q, hq⟩ := rat_near (N i j).im δ hδ
    exact ⟨p, q, hp, hq⟩
  choose P Q hPQ using h1
  refine ⟨fun i j => ⟨((P i j : ℝ) + (P j i : ℝ)) / 2, ((Q i j : ℝ) - (Q j i : ℝ)) / 2⟩, ?_, ?_, ?_⟩
  · intro i j
    apply Complex.ext <;> simp <;> ring
  · intro i j
    exact ⟨(P i j + P j i) / 2, (Q i j - Q j i) / 2, by push_cast; ring, by push_cast; ring⟩
  · intro i j
    have hji := hN i j
    have hre : (N j i).re = (N i j).re := by rw [hji]; simp
    have him : (N j i).im = -(N i j).im := by rw [hji]; simp
    have a1 := abs_lt.1 (hPQ i j).1
    have a2 := abs_lt.1 (hPQ j i).1
    have a3 := abs_lt.1 (hPQ i j).2
    have a4 := abs_lt.1 (hPQ j i).2
    simp only [Complex.sub_re, Complex.sub_im]
    rw [hre] at a2
    rw [him] at a4
    constructor <;> rw [abs_lt] <;> constructor <;> linarith

theorem entry_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i j, |(M i j).re| ≤ B ∧ |(M i j).im| ≤ B := by
  refine ⟨∑ i, ∑ j, (|(M i j).re| + |(M i j).im|), by positivity, fun i j => ?_⟩
  have h1 : |(M i j).re| + |(M i j).im| ≤ ∑ j', (|(M i j').re| + |(M i j').im|) :=
    Finset.single_le_sum (f := fun j' => |(M i j').re| + |(M i j').im|) (fun j' _ => by positivity)
      (Finset.mem_univ j)
  have h2 : ∑ j', (|(M i j').re| + |(M i j').im|) ≤ ∑ i', ∑ j', (|(M i' j').re| + |(M i' j').im|) :=
    Finset.single_le_sum (f := fun i' => ∑ j', (|(M i' j').re| + |(M i' j').im|))
      (fun i' _ => by positivity) (Finset.mem_univ i)
  constructor <;> linarith [abs_nonneg (M i j).re, abs_nonneg (M i j).im]

theorem exists_small (K L M1 M2 : ℝ) (hK : 0 < K) (hL : 0 < L) (hM1 : 0 < M1) (hM2 : 0 < M2) :
    ∃ c : ℝ, 0 < c ∧ c * K ≤ M1 ∧ c * L ≤ M2 := by
  refine ⟨min (M1 / K) (M2 / L), lt_min (by positivity) (by positivity), ?_, ?_⟩
  · calc min (M1 / K) (M2 / L) * K ≤ M1 / K * K := mul_le_mul_of_nonneg_right (min_le_left _ _) hK.le
      _ = M1 := by field_simp
  · calc min (M1 / K) (M2 / L) * L ≤ M2 / L * L := mul_le_mul_of_nonneg_right (min_le_right _ _) hL.le
      _ = M2 := by field_simp

theorem shrink_bound (x y a b B : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : |x| ≤ B) (hy : |y| ≤ 1) :
    |(1 - a) * x + b * y - x| ≤ a * B + b := by
  have hx' := abs_le.1 hx
  have hy' := abs_le.1 hy
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx'.2 ha, mul_le_mul_of_nonneg_left hy'.2 hb,
    mul_le_mul_of_nonneg_left hx'.1 ha, mul_le_mul_of_nonneg_left hy'.1 hb]

theorem one_entry {n : ℕ} (i j : Fin n) :
    |((1 : Matrix (Fin n) (Fin n) ℂ) i j).re| ≤ 1 ∧ ((1 : Matrix (Fin n) (Fin n) ℂ) i j).im = 0 := by
  rw [Matrix.one_apply]
  split_ifs <;> simp

theorem form_comb {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (a b : ℝ) (v : Fin n → ℂ) :
    (∑ i, ∑ j, star (v i) * ((a : ℂ) * M i j + (b : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) i j) * v j).re =
      a * (∑ i, ∑ j, star (v i) * M i j * v j).re + b * ∑ i, Complex.normSq (v i) := by
  have h1 : ∀ i j, star (v i) * ((a : ℂ) * M i j + (b : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) i j) * v j =
      (a : ℂ) * (star (v i) * M i j * v j) + (b : ℂ) * (if i = j then star (v i) * v j else 0) := by
    intro i j
    rw [Matrix.one_apply]
    split_ifs <;> ring
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hs : (∑ i, star (v i) * v i).re = ∑ i, Complex.normSq (v i) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hs]

theorem herm_add {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (hA : Herm A) (hB : Herm B) : Herm (A + B) := by
  intro i j; simp only [Matrix.add_apply, hA i j, hB i j, star_add]

theorem herm_sub {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (hA : Herm A) (hB : Herm B) : Herm (A - B) := by
  intro i j; simp only [Matrix.sub_apply, hA i j, hB i j, star_sub]

theorem herm_one (n : ℕ) : Herm (1 : Matrix (Fin n) (Fin n) ℂ) := by
  intro i j
  simp only [Matrix.one_apply]
  split_ifs with h1 h2 h2 <;> simp_all [eq_comm]

theorem herm_zero (n : ℕ) : Herm (0 : Matrix (Fin n) (Fin n) ℂ) := by
  intro i j; simp

theorem herm_sum {n : ℕ} {ι : Type} (s : Finset ι) (M : ι → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i ∈ s, Herm (M i)) : Herm (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using herm_zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact herm_add (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem pos_zero (n : ℕ) : Pos (0 : Matrix (Fin n) (Fin n) ℂ) := ⟨herm_zero n, fun v => by simp⟩

theorem pos_add {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (hA : Pos A) (hB : Pos B) : Pos (A + B) := by
  refine ⟨herm_add hA.1 hB.1, fun v => ?_⟩
  have e : (∑ i, ∑ j, star (v i) * (A + B) i j * v j) =
      (∑ i, ∑ j, star (v i) * A i j * v j) + ∑ i, ∑ j, star (v i) * B i j * v j := by
    simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  rw [e, Complex.add_re]
  exact add_nonneg (hA.2 v) (hB.2 v)

theorem pos_sum {n : ℕ} {ι : Type} (s : Finset ι) (M : ι → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i ∈ s, Pos (M i)) : Pos (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pos_zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact pos_add (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem gaussRat_add {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (hA : GaussRat A) (hB : GaussRat B) :
    GaussRat (A + B) := by
  intro i j
  obtain ⟨p, q, hp, hq⟩ := hA i j
  obtain ⟨p', q', hp', hq'⟩ := hB i j
  exact ⟨p + p', q + q', by simp [hp, hp'], by simp [hq, hq']⟩

theorem gaussRat_sub {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (hA : GaussRat A) (hB : GaussRat B) :
    GaussRat (A - B) := by
  intro i j
  obtain ⟨p, q, hp, hq⟩ := hA i j
  obtain ⟨p', q', hp', hq'⟩ := hB i j
  exact ⟨p - p', q - q', by simp [hp, hp'], by simp [hq, hq']⟩

theorem gaussRat_one (n : ℕ) : GaussRat (1 : Matrix (Fin n) (Fin n) ℂ) := by
  intro i j
  by_cases h : i = j
  · subst h
    exact ⟨1, 0, by simp [Matrix.one_apply_eq], by simp [Matrix.one_apply_eq]⟩
  · exact ⟨0, 0, by simp [h], by simp [h]⟩

theorem gaussRat_zero (n : ℕ) : GaussRat (0 : Matrix (Fin n) (Fin n) ℂ) := fun i j => ⟨0, 0, by simp, by simp⟩

theorem gaussRat_sum {n : ℕ} {ι : Type} (s : Finset ι) (M : ι → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i ∈ s, GaussRat (M i)) : GaussRat (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gaussRat_zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact gaussRat_add (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem herm_shrink {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (hE : Herm E) (a b : ℝ) :
    Herm (fun i j => (a : ℂ) * E i j + (b : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) i j) := by
  intro i j
  simp only
  rw [hE i j, herm_one n i j, star_add, star_mul', star_mul']
  simp only [Complex.star_def, Complex.conj_ofReal]

theorem effects_dense {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (hE : PosContraction E) (ε : ℝ) (hε : 0 < ε) :
    ∃ E' : Matrix (Fin n) (Fin n) ℂ, PosContraction E' ∧ GaussRat E' ∧ Near ε E' E := by
  obtain ⟨B, hB0, hB⟩ := entry_bound E
  obtain ⟨t, ht0, ht1, htε⟩ := exists_small 1 (4 * (B + 1)) 1 ε one_pos (by positivity) one_pos hε
  obtain ⟨δ, hδ0, hδt, hδε⟩ := exists_small (4 * (n : ℝ) + 4) 4 t ε (by positivity) (by norm_num) ht0 hε
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin n) (Fin n) ℂ, ∀ i j,
      N i j = ((1 - t : ℝ) : ℂ) * E i j + ((t / 2 : ℝ) : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) i j :=
    ⟨_, fun _ _ => rfl⟩
  have hNf : N = fun i j => ((1 - t : ℝ) : ℂ) * E i j + ((t / 2 : ℝ) : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) i j :=
    funext fun i => funext fun j => hN i j
  have h1N : (1 - N) = fun i j => ((1 - t : ℝ) : ℂ) * (1 - E) i j +
      ((t / 2 : ℝ) : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
    funext i j
    simp only [Matrix.sub_apply, hN]
    push_cast
    ring
  have hNh : Herm N := by rw [hNf]; exact herm_shrink E hE.1.1 _ _
  have hS : ∀ v : Fin n → ℂ, 0 ≤ ∑ i, Complex.normSq (v i) :=
    fun v => Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)
  have hmN : ∀ v : Fin n → ℂ, t / 2 * ∑ i, Complex.normSq (v i) ≤ (∑ i, ∑ j, star (v i) * N i j * v j).re := by
    intro v
    rw [hNf, form_comb]
    have := hE.1.2 v
    nlinarith
  have hm1N : ∀ v : Fin n → ℂ, t / 2 * ∑ i, Complex.normSq (v i) ≤
      (∑ i, ∑ j, star (v i) * (1 - N) i j * v j).re := by
    intro v
    rw [h1N, form_comb]
    have := hE.2.2 v
    nlinarith
  obtain ⟨R, hRh, hRq, hRn⟩ := herm_rat_near N hNh δ hδ0
  have hc : 2 * (n : ℝ) * δ ≤ t / 2 := by nlinarith
  refine ⟨R, ⟨pos_of_near R N δ (t / 2) hRh (fun i j => ⟨(hRn i j).1.le, (hRn i j).2.le⟩) hmN hc,
    pos_of_near (1 - R) (1 - N) δ (t / 2) (herm_sub (herm_one n) hRh) (fun i j => ?_) hm1N hc⟩, hRq, ?_⟩
  · have e : (1 - R) i j - (1 - N) i j = -(R i j - N i j) := by simp only [Matrix.sub_apply]; ring
    rw [e, Complex.neg_re, Complex.neg_im, abs_neg, abs_neg]
    exact ⟨(hRn i j).1.le, (hRn i j).2.le⟩
  · intro i j
    have hre : |(N i j - E i j).re| ≤ t * B + t / 2 := by
      have := shrink_bound (E i j).re ((1 : Matrix (Fin n) (Fin n) ℂ) i j).re t (t / 2) B ht0.le (by positivity)
        (hB i j).1 (one_entry i j).1
      rw [hN, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      exact this
    have him : |(N i j - E i j).im| ≤ t * B + t / 2 := by
      have := shrink_bound (E i j).im ((1 : Matrix (Fin n) (Fin n) ℂ) i j).im t (t / 2) B ht0.le (by positivity)
        (hB i j).2 (by rw [(one_entry i j).2]; simp)
      rw [hN, Complex.sub_im, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
      exact this
    have e : R i j - E i j = (R i j - N i j) + (N i j - E i j) := by ring
    rw [e, Complex.add_re, Complex.add_im]
    have a1 := (hRn i j).1
    have a2 := (hRn i j).2
    constructor
    · calc |(R i j - N i j).re + (N i j - E i j).re| ≤ |(R i j - N i j).re| + |(N i j - E i j).re| := abs_add_le _ _
        _ < ε := by nlinarith
    · calc |(R i j - N i j).im + (N i j - E i j).im| ≤ |(R i j - N i j).im| + |(N i j - E i j).im| := abs_add_le _ _
        _ < ε := by nlinarith


theorem herm_diag_im {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ} (hR : Herm R) (i : Fin n) : (R i i).im = 0 := by
  have h := congrArg Complex.im (hR i i)
  rw [Complex.star_def, Complex.conj_im] at h
  linarith

theorem states_dense {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (hρ : Density ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ' : Matrix (Fin n) (Fin n) ℂ, Density ρ' ∧ GaussRat ρ' ∧ Near ε ρ' ρ := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      have := hρ.2
      simp [tr] at this
    · exact h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨B, hB0, hB⟩ := entry_bound ρ
  obtain ⟨c, hc0, hc1, hcε⟩ := exists_small ((n : ℝ) + 1) (4 * ((n : ℝ) + 1) * (B + 1)) 1 ε (by positivity)
    (by positivity) one_pos hε
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin n) (Fin n) ℂ, ∀ i j,
      N i j = ((1 - c * n : ℝ) : ℂ) * ρ i j + ((c : ℝ) : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) i j :=
    ⟨_, fun _ _ => rfl⟩
  have hNf : N = fun i j => ((1 - c * n : ℝ) : ℂ) * ρ i j + ((c : ℝ) : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) i j :=
    funext fun i => funext fun j => hN i j
  have hNh : Herm N := by rw [hNf]; exact herm_shrink ρ hρ.1.1 _ _
  have hρtr : ∑ i, ρ i i = 1 := hρ.2
  have htrN : ∑ k, (N k k).re = 1 := by
    simp only [hN, Complex.add_re, Complex.re_ofReal_mul, Matrix.one_apply_eq, mul_one,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Complex.re_sum, hρtr, Complex.one_re, Complex.ofReal_re]
    ring
  have hmN : ∀ v : Fin n → ℂ, c * ∑ i, Complex.normSq (v i) ≤ (∑ i, ∑ j, star (v i) * N i j * v j).re := by
    intro v
    rw [hNf, form_comb]
    have := hρ.1.2 v
    have h1 : 0 ≤ 1 - c * n := by nlinarith
    nlinarith [mul_nonneg h1 this]
  obtain ⟨δ, hδ0, hδc, hδε⟩ := exists_small (2 * (n : ℝ) * ((n : ℝ) + 1) + 1) (4 * ((n : ℝ) + 1)) c ε
    (by positivity) (by positivity) hc0 hε
  obtain ⟨R, hRh, hRq, hRn⟩ := herm_rat_near N hNh δ hδ0
  set i0 : Fin n := ⟨0, hn⟩
  set d : ℝ := 1 - ∑ k, (R k k).re with hd
  obtain ⟨R', hR'⟩ : ∃ R' : Matrix (Fin n) (Fin n) ℂ, ∀ i j,
      R' i j = R i j + (if i = i0 ∧ j = i0 then ((d : ℝ) : ℂ) else 0) := ⟨_, fun _ _ => rfl⟩
  have hdle : |d| ≤ n * δ := by
    have e : d = -∑ k, (R k k - N k k).re := by
      rw [hd, ← htrN]
      simp only [Complex.sub_re, Finset.sum_sub_distrib]
      ring
    rw [e, abs_neg]
    calc |∑ k, (R k k - N k k).re| ≤ ∑ k, |(R k k - N k k).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, δ := Finset.sum_le_sum (fun k _ => (hRn k k).1.le)
      _ = n * δ := by simp
  have hR'h : Herm R' := by
    intro i j
    rw [hR', hR', hRh i j, star_add]
    by_cases h : i = i0 ∧ j = i0
    · have h' : j = i0 ∧ i = i0 := ⟨h.2, h.1⟩
      rw [if_pos h, if_pos h', Complex.star_def, Complex.conj_ofReal]
    · have h' : ¬ (j = i0 ∧ i = i0) := fun h' => h ⟨h'.2, h'.1⟩
      rw [if_neg h, if_neg h', star_zero]
  have hR'q : GaussRat R' := by
    have hdq : ∃ p : ℚ, d = p := by
      choose P Q hP hQ using hRq
      refine ⟨1 - ∑ k, P k k, ?_⟩
      rw [hd]
      simp only [hP, Rat.cast_sub, Rat.cast_one]
      rw [show ((∑ k, P k k : ℚ) : ℝ) = ∑ k, ((P k k : ℚ) : ℝ) from map_sum (Rat.castHom ℝ) _ _]
    obtain ⟨p, hp⟩ := hdq
    intro i j
    obtain ⟨a, b, ha, hb⟩ := hRq i j
    by_cases h : i = i0 ∧ j = i0
    · exact ⟨a + p, b, by rw [hR', if_pos h, Complex.add_re, Complex.ofReal_re, ha, hp]; push_cast; ring,
        by rw [hR', if_pos h, Complex.add_im, Complex.ofReal_im, hb, add_zero]⟩
    · exact ⟨a, b, by rw [hR', if_neg h, add_zero, ha], by rw [hR', if_neg h, add_zero, hb]⟩
  have htrR' : tr R' = 1 := by
    apply Complex.ext
    · unfold tr
      rw [Complex.re_sum]
      simp only [hR', Complex.add_re]
      rw [Finset.sum_add_distrib]
      have : ∑ x : Fin n, (if x = i0 ∧ x = i0 then ((d : ℝ) : ℂ) else 0).re = d := by
        simp only [and_self]
        rw [Finset.sum_eq_single i0]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ i0) h
      rw [this, hd, Complex.one_re]
      ring
    · unfold tr
      rw [Complex.im_sum]
      simp only [hR', Complex.add_im, herm_diag_im hRh, zero_add, Complex.one_im]
      refine Finset.sum_eq_zero (fun x _ => ?_)
      split_ifs <;> simp
  have hnear : ∀ i j, |(R' i j - N i j).re| ≤ ((n : ℝ) + 1) * δ ∧ |(R' i j - N i j).im| ≤ ((n : ℝ) + 1) * δ := by
    intro i j
    have e : R' i j - N i j = (R i j - N i j) + (if i = i0 ∧ j = i0 then ((d : ℝ) : ℂ) else 0) := by
      rw [hR']; ring
    rw [e, Complex.add_re, Complex.add_im]
    have a1 := (hRn i j).1
    have a2 := (hRn i j).2
    by_cases h : i = i0 ∧ j = i0
    · rw [if_pos h, Complex.ofReal_re, Complex.ofReal_im, add_zero]
      constructor
      · calc |(R i j - N i j).re + d| ≤ |(R i j - N i j).re| + |d| := abs_add_le _ _
          _ ≤ (n + 1) * δ := by nlinarith
      · nlinarith [abs_nonneg (R i j - N i j).im]
    · rw [if_neg h, Complex.zero_re, Complex.zero_im, add_zero, add_zero]
      constructor <;> nlinarith [abs_nonneg (R i j - N i j).im]
  refine ⟨R', ⟨pos_of_near R' N (((n : ℝ) + 1) * δ) c hR'h hnear hmN (by nlinarith), htrR'⟩, hR'q, ?_⟩
  intro i j
  have hcn : 0 ≤ c * n := by positivity
  have hre : |(N i j - ρ i j).re| ≤ c * n * B + c := by
    have := shrink_bound (ρ i j).re ((1 : Matrix (Fin n) (Fin n) ℂ) i j).re (c * n) c B hcn hc0.le
      (hB i j).1 (one_entry i j).1
    rw [hN, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    exact this
  have him : |(N i j - ρ i j).im| ≤ c * n * B + c := by
    have := shrink_bound (ρ i j).im ((1 : Matrix (Fin n) (Fin n) ℂ) i j).im (c * n) c B hcn hc0.le
      (hB i j).2 (by rw [(one_entry i j).2]; simp)
    rw [hN, Complex.sub_im, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    exact this
  have e : R' i j - ρ i j = (R' i j - N i j) + (N i j - ρ i j) := by ring
  rw [e, Complex.add_re, Complex.add_im]
  have b1 := (hnear i j).1
  have b2 := (hnear i j).2
  constructor
  · calc |(R' i j - N i j).re + (N i j - ρ i j).re| ≤ |(R' i j - N i j).re| + |(N i j - ρ i j).re| :=
        abs_add_le _ _
      _ < ε := by nlinarith
  · calc |(R' i j - N i j).im + (N i j - ρ i j).im| ≤ |(R' i j - N i j).im| + |(N i j - ρ i j).im| :=
        abs_add_le _ _
      _ < ε := by nlinarith


theorem msum_apply {n : ℕ} {ι : Type} (s : Finset ι) (M : ι → Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (∑ m ∈ s, M m) i j = ∑ m ∈ s, M m i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_apply, ih]

theorem measurements_dense {n k : ℕ} (Es : Fin k → Matrix (Fin n) (Fin n) ℂ) (hE : ∀ l, PosContraction (Es l))
    (hs : ∑ l, Es l = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ Es' : Fin k → Matrix (Fin n) (Fin n) ℂ, (∀ l, PosContraction (Es' l) ∧ GaussRat (Es' l)) ∧
      (∑ l, Es' l = 1) ∧ ∀ l, Near ε (Es' l) (Es l) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact ⟨Es, fun l => ⟨hE l, fun a => a.elim0⟩, hs, fun l a => a.elim0⟩
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      have := congrFun (congrFun hs ⟨0, hn⟩) ⟨0, hn⟩
      simp at this
    · exact h
  have hsij : ∀ i j, ∑ l, Es l i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
    intro i j
    rw [← hs, msum_apply]
  have hB' : ∃ B : ℝ, 0 ≤ B ∧ ∀ l i j, |(Es l i j).re| ≤ B ∧ |(Es l i j).im| ≤ B := by
    choose Bs hBs0 hBs using fun l => entry_bound (Es l)
    refine ⟨∑ l, Bs l, Finset.sum_nonneg (fun l _ => hBs0 l), fun l i j => ?_⟩
    have := Finset.single_le_sum (f := Bs) (fun l _ => hBs0 l) (Finset.mem_univ l)
    exact ⟨le_trans (hBs l i j).1 this, le_trans (hBs l i j).2 this⟩
  obtain ⟨B, hB0, hB⟩ := hB'
  obtain ⟨c, hc0, hc1, hcε⟩ := exists_small ((k : ℝ) + 1) (4 * ((k : ℝ) + 1) * (B + 1)) 1 ε (by positivity)
    (by positivity) one_pos hε
  obtain ⟨N, hN⟩ : ∃ N : Fin k → Matrix (Fin n) (Fin n) ℂ, ∀ l i j,
      N l i j = ((1 - c * k : ℝ) : ℂ) * Es l i j + ((c : ℝ) : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) i j :=
    ⟨_, fun _ _ _ => rfl⟩
  have hNf : ∀ l, N l = fun i j => ((1 - c * k : ℝ) : ℂ) * Es l i j +
      ((c : ℝ) : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) i j :=
    fun l => funext fun i => funext fun j => hN l i j
  have hNh : ∀ l, Herm (N l) := fun l => by rw [hNf l]; exact herm_shrink (Es l) (hE l).1.1 _ _
  have hsumN : ∑ l, N l = 1 := by
    funext i j
    rw [msum_apply]
    simp only [hN, Finset.sum_add_distrib, ← Finset.mul_sum, hsij, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hmN : ∀ l, ∀ v : Fin n → ℂ, c * ∑ i, Complex.normSq (v i) ≤ (∑ i, ∑ j, star (v i) * N l i j * v j).re := by
    intro l v
    rw [hNf l, form_comb]
    have := (hE l).1.2 v
    have h1 : 0 ≤ 1 - c * k := by nlinarith
    nlinarith [mul_nonneg h1 this]
  obtain ⟨δ, hδ0, hδc, hδε⟩ := exists_small (2 * (n : ℝ) * (k : ℝ) + 1) (4 * (k : ℝ)) c ε
    (by positivity) (by positivity) hc0 hε
  choose R0 hR0h hR0q hR0n using fun l => herm_rat_near (N l) (hNh l) δ hδ0
  set last : Fin k := ⟨k - 1, by omega⟩
  obtain ⟨R, hR⟩ : ∃ R : Fin k → Matrix (Fin n) (Fin n) ℂ, ∀ l,
      R l = if l = last then 1 - ∑ m ∈ Finset.univ.erase last, R0 m else R0 l := ⟨_, fun _ => rfl⟩
  have hRne : ∀ l, l ≠ last → R l = R0 l := fun l h => by rw [hR, if_neg h]
  have hRsum : ∑ l, R l = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last), hR last, if_pos rfl,
      Finset.sum_congr rfl (fun l hl => hRne l (Finset.ne_of_mem_erase hl))]
    exact sub_add_cancel _ _
  have hRh : ∀ l, Herm (R l) := by
    intro l
    by_cases h : l = last
    · rw [hR, if_pos h]
      exact herm_sub (herm_one n) (herm_sum _ _ (fun m _ => hR0h m))
    · rw [hRne l h]; exact hR0h l
  have hRq : ∀ l, GaussRat (R l) := by
    intro l
    by_cases h : l = last
    · rw [hR, if_pos h]
      exact gaussRat_sub (gaussRat_one n) (gaussRat_sum _ _ (fun m _ => hR0q m))
    · rw [hRne l h]; exact hR0q l
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnear : ∀ l i j, |(R l i j - N l i j).re| ≤ (k : ℝ) * δ ∧ |(R l i j - N l i j).im| ≤ (k : ℝ) * δ := by
    intro l i j
    by_cases h : l = last
    · have hNl : N last = 1 - ∑ m ∈ Finset.univ.erase last, N m := by
        rw [← hsumN, ← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
        exact (add_sub_cancel_right _ _).symm
      have e : R l i j - N l i j = -∑ m ∈ Finset.univ.erase last, (R0 m i j - N m i j) := by
        rw [h, hR, if_pos rfl, hNl]
        simp only [Matrix.sub_apply, msum_apply, Finset.sum_sub_distrib]
        ring
      have hcard : ((Finset.univ.erase last).card : ℝ) ≤ k := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have : k - 1 ≤ k := Nat.sub_le k 1
        exact_mod_cast this
      rw [e, Complex.neg_re, Complex.neg_im, abs_neg, abs_neg, Complex.re_sum, Complex.im_sum]
      constructor
      · calc |∑ m ∈ Finset.univ.erase last, (R0 m i j - N m i j).re|
            ≤ ∑ m ∈ Finset.univ.erase last, |(R0 m i j - N m i j).re| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _m ∈ Finset.univ.erase last, δ := Finset.sum_le_sum (fun m _ => (hR0n m i j).1.le)
          _ = ((Finset.univ.erase last).card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ k * δ := mul_le_mul_of_nonneg_right hcard hδ0.le
      · calc |∑ m ∈ Finset.univ.erase last, (R0 m i j - N m i j).im|
            ≤ ∑ m ∈ Finset.univ.erase last, |(R0 m i j - N m i j).im| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _m ∈ Finset.univ.erase last, δ := Finset.sum_le_sum (fun m _ => (hR0n m i j).2.le)
          _ = ((Finset.univ.erase last).card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ k * δ := mul_le_mul_of_nonneg_right hcard hδ0.le
    · rw [hRne l h]
      constructor <;> nlinarith [(hR0n l i j).1, (hR0n l i j).2]
  have hpos : ∀ l, Pos (R l) := fun l =>
    pos_of_near (R l) (N l) ((k : ℝ) * δ) c (hRh l) (hnear l) (hmN l) (by nlinarith)
  refine ⟨R, fun l => ⟨⟨hpos l, ?_⟩, hRq l⟩, hRsum, fun l i j => ?_⟩
  · have e : 1 - R l = ∑ m ∈ Finset.univ.erase l, R m := by
      rw [← hRsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
      exact add_sub_cancel_left _ _
    rw [e]
    exact pos_sum _ _ (fun m _ => hpos m)
  · have hck : 0 ≤ c * k := by positivity
    have hre : |(N l i j - Es l i j).re| ≤ c * k * B + c := by
      have := shrink_bound (Es l i j).re ((1 : Matrix (Fin n) (Fin n) ℂ) i j).re (c * k) c B hck hc0.le
        (hB l i j).1 (one_entry i j).1
      rw [hN, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      exact this
    have him : |(N l i j - Es l i j).im| ≤ c * k * B + c := by
      have := shrink_bound (Es l i j).im ((1 : Matrix (Fin n) (Fin n) ℂ) i j).im (c * k) c B hck hc0.le
        (hB l i j).2 (by rw [(one_entry i j).2]; simp)
      rw [hN, Complex.sub_im, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
      exact this
    have e : R l i j - Es l i j = (R l i j - N l i j) + (N l i j - Es l i j) := by ring
    rw [e, Complex.add_re, Complex.add_im]
    have b1 := (hnear l i j).1
    have b2 := (hnear l i j).2
    constructor
    · calc |(R l i j - N l i j).re + (N l i j - Es l i j).re|
          ≤ |(R l i j - N l i j).re| + |(N l i j - Es l i j).re| := abs_add_le _ _
        _ < ε := by nlinarith
    · calc |(R l i j - N l i j).im + (N l i j - Es l i j).im|
          ≤ |(R l i j - N l i j).im| + |(N l i j - Es l i j).im| := abs_add_le _ _
        _ < ε := by nlinarith


/-- 4. The literal KSaturation gives the Gaussian-rational reading. -/
theorem the_literal_saturation_gives_the_gaussian_rational_reading {F : Fragment} (R : SoundRep F)
    (h : KSaturation R) : KSaturationRational R :=
  ⟨fun E hE _ => h.1 E hE, fun ρ hρ _ => h.2.1 ρ hρ, fun k Es hE hs => h.2.2 k Es (fun i => (hE i).1) hs⟩

/-- 4. The Gaussian-rational reading gives the closure reading. -/
theorem the_gaussian_rational_reading_gives_the_closure_reading {F : Fragment} (R : SoundRep F)
    (h : KSaturationRational R) : KSaturationClosure R := by
  refine ⟨fun E hE ε hε => ?_, fun ρ hρ ε hε => ?_, fun k Es hE hs ε hε => ?_⟩
  · obtain ⟨E', hE', hq, hnear⟩ := effects_dense E hE ε hε
    obtain ⟨x, hx⟩ := h.1 E' hE' hq
    exact ⟨x, by rw [hx]; exact hnear⟩
  · obtain ⟨ρ', hρ', hq, hnear⟩ := states_dense ρ hρ ε hε
    obtain ⟨s, hs'⟩ := h.2.1 ρ' hρ' hq
    exact ⟨s, by rw [hs']; exact hnear⟩
  · obtain ⟨Es', hEs', hs', hnear⟩ := measurements_dense Es hE hs ε hε
    obtain ⟨m, σ, hm⟩ := h.2.2 k Es' hEs' hs'
    exact ⟨m, σ, fun o => by rw [hm o]; exact hnear (σ o)⟩

/-- 4. So the literal KSaturation gives the closure reading. -/
theorem the_literal_saturation_gives_the_closure_reading {F : Fragment} (R : SoundRep F)
    (h : KSaturation R) : KSaturationClosure R :=
  the_gaussian_rational_reading_gives_the_closure_reading R
    (the_literal_saturation_gives_the_gaussian_rational_reading R h)

/-- 5. The full finite quantum model meets both readings. -/
theorem the_full_model_meets_both_readings (n : ℕ) :
    ∃ R : SoundRep (fullModel n), R.n = n ∧ KSaturationRational R ∧ KSaturationClosure R := by
  obtain ⟨R, hn, h⟩ := the_full_model_meets_the_saturation_K n
  exact ⟨R, hn, the_literal_saturation_gives_the_gaussian_rational_reading R h,
    the_literal_saturation_gives_the_closure_reading R h⟩

/-- 6. The fragment of one state and one effect fails the closure reading. -/
theorem one_state_and_one_effect_fails_the_closure_reading :
    ¬ KSaturationClosure (F := ⟨Unit, Unit, Empty, fun _ => Empty, fun _ => inferInstance, fun m => Empty.elim m,
      fun _ _ => 1⟩)
      { n := 1
        ρ := fun _ => 1
        e := fun _ => 1
        effects_pos := fun _ => ⟨pos_one_one, by rw [sub_self]; exact pos_zero_one⟩
        states_density := fun _ => ⟨pos_one_one, by simp [tr]⟩
        meas_sum := fun m => Empty.elim m
        weight_trace := fun _ _ => by simp [tr] } := by
  rintro ⟨hE, -, -⟩
  obtain ⟨x, hx⟩ := hE 0 ⟨pos_zero_one, by rw [sub_zero]; exact pos_one_one⟩ (1 / 2) (by norm_num)
  have h := (hx 0 0).1
  norm_num at h

/-- 6. And so it fails the Gaussian-rational reading. -/
theorem one_state_and_one_effect_fails_the_gaussian_rational_reading :
    ¬ KSaturationRational (F := ⟨Unit, Unit, Empty, fun _ => Empty, fun _ => inferInstance, fun m => Empty.elim m,
      fun _ _ => 1⟩)
      { n := 1
        ρ := fun _ => 1
        e := fun _ => 1
        effects_pos := fun _ => ⟨pos_one_one, by rw [sub_self]; exact pos_zero_one⟩
        states_density := fun _ => ⟨pos_one_one, by simp [tr]⟩
        meas_sum := fun m => Empty.elim m
        weight_trace := fun _ _ => by simp [tr] } :=
  fun h => one_state_and_one_effect_fails_the_closure_reading
    (the_gaussian_rational_reading_gives_the_closure_reading _ h)

/-- 7. The strong target gives the strong target held to the closure reading. -/
theorem the_strong_target_gives_the_strong_target_held_to_the_closure_reading (F : Fragment) (P : Processes F)
    (h : StrongTarget F P) : StrongTargetClosure F P := by
  obtain ⟨R, hP, hS, hK⟩ := h
  exact ⟨R, hP, the_literal_saturation_gives_the_closure_reading R hS, hK⟩

end APFTarget
