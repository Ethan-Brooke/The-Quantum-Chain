/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 304, 2026-11-29; not gated, not reviewed)
name: APFOne_the_one_worlds_four_instruments_meet_the_closure_reading_and_their_process_trees_come_near_every_unitary_at_every_situation
title: At every situation, whichever way carries, the fragment of labelled trees of the one world's clean gadget,
 x-reading, quarter word and weak gadget meets the closure reading, and their process trees come as near as one
 likes to every unitary, as channels
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 21:54 Pacific: "Good keep going". This seat's ledger 90 (22:11),
 piece P1. Sib's row 171 (M4: the four instruments, their sem and shapes, and the generic closure theorem, whose sem
 and shape steps this one follows). This seat's pass 295 (process trees, every_unitary_is_approached_by_a_process_tree,
 ad_scalar_smul) and pass 297 (quarterRaw_K, quarterK1_class, qwKtab_fit, normSq_scale', scale_ne_zero, D_smul_mid).
status: PROVED, from the files named; no hypothesis.
statement: in words.
 1. (ad_of_sandwich) If K's sandwich of every matrix is w times V's, then K's channel on every matrix is w times V's.
    Read at the matrix units, the two say the same.
 2. (normSq_gauss, gauss_pair, norm_of_normSq_one, gauss_unitary) A unitary two by two matrix of Gaussian numbers is a
    unit times a turn about the third axis, or a unit times the exchange of the two parts after such a turn.
 3. (cpart_gauss, branchMap_gauss, branchMapSecond_gauss, quarterK1_gauss, qwKtab_gauss) The entries of the branch
    maps the world's runs leave, and so of the quarter word's table at each class place, are Gaussian numbers.
 4. (quarterRaw_chan_shape) At every situation, whichever way carries, the quarter word's raw instrument has the
    quarter turn's shape as channels. Each success is a twenty-fourth of a turned balanced quarter turn's channel, the
    successes weighing two thirds in all. Each miss is a forty-eighth of the channel of a turn, or of the exchange
    after a turn.
 5. (the_one_worlds_four_instruments_meet_the_closure_reading_and_their_process_trees_come_near_every_unitary) There
    are instruments at every situation whose operators and next situations are exactly the world's clean gadget, its
    x-reading, its quarter word and its weak gadget. At every s0 the fragment of their labelled trees has a sound
    representation of rank two meeting KSaturationClosure, as in row 171. And for every situation s, every unitary M
    and every ε above nought, some process tree of them at s has a channel ε-near M's: on every matrix small in the
    form with bound one, the difference is small with bound ε.
note: A process tree is a steered tree of the instruments whose outcomes are summed, so its channel is the sum over
 its leaves of the branch maps' channels taken in turn. This is piece P1 of ledger 90. That the world's processes
 include such trees is not said here; it is asked of the author (22:06). Nothing here acts on the bridge's mixtures.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_one_worlds_clean_gadget_x_reading_quarter_word_and_weak_gadget_give_the_fragment_of_labelled_trees_a_sound_representation_meeting_the_closure_reading_measurements_included
import Theorems.Thm_APFProc_process_trees_of_available_instruments_with_the_shapes_of_a_turn_and_a_quarter_turn_meet_the_step_laws_so_every_unitary_is_approached_by_a_process_tree

set_option autoImplicit false
open Matrix APFSib.Steering APFSib.Fragment APFProc.Channels ComplexConjugate

namespace APFOne.WorldProc

/-- An effect sandwich read at the matrix units gives the channel. -/
theorem ad_of_sandwich (K V : M2) (w : ℝ) (h : ∀ F : M2, Kᴴ * F * K = ((w : ℝ) : ℂ) • (Vᴴ * F * V)) (ρ : M2) :
    ad K ρ = ((w : ℝ) : ℂ) • ad V ρ := by
  have hu : ∀ x y a b : Fin 2, K x a * conj (K y b) = ((w : ℝ) : ℂ) * (V x a * conj (V y b)) := by
    intro x y a b
    have e := congrFun (congrFun (h (Matrix.single y x 1)) b) a
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, smul_eq_mul, RCLike.star_def] at e
    fin_cases x <;> fin_cases y <;> simp at e ⊢ <;> linear_combination e
  ext x y
  simp only [ad, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    RCLike.star_def]
  linear_combination ρ 0 0 * hu x y 0 0 + ρ 1 0 * hu x y 1 0 + ρ 0 1 * hu x y 0 1 + ρ 1 1 * hu x y 1 1

/-- The squared size of a Gaussian number is the sum of its parts' squares. -/
theorem normSq_gauss (z : GaussianInt) :
    Complex.normSq (GaussianInt.toComplex z) = ((z.re ^ 2 + z.im ^ 2 : ℤ) : ℝ) := by
  rw [Complex.normSq_apply, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
  push_cast; ring

/-- Two Gaussian numbers whose squared sizes sum to one: one is nought and the other of size one. -/
theorem gauss_pair (z w : GaussianInt)
    (h : Complex.normSq (GaussianInt.toComplex z) + Complex.normSq (GaussianInt.toComplex w) = 1) :
    (GaussianInt.toComplex z = 0 ∧ Complex.normSq (GaussianInt.toComplex w) = 1) ∨
    (Complex.normSq (GaussianInt.toComplex z) = 1 ∧ GaussianInt.toComplex w = 0) := by
  rw [normSq_gauss, normSq_gauss] at h
  have hz : (0 : ℤ) ≤ z.re ^ 2 + z.im ^ 2 := by positivity
  have hw : (0 : ℤ) ≤ w.re ^ 2 + w.im ^ 2 := by positivity
  have hi : z.re ^ 2 + z.im ^ 2 + (w.re ^ 2 + w.im ^ 2) = 1 := by exact_mod_cast h
  rcases (show z.re ^ 2 + z.im ^ 2 = 0 ∨ z.re ^ 2 + z.im ^ 2 = 1 by omega) with h0 | h1
  · left
    refine ⟨?_, ?_⟩
    · rw [← Complex.normSq_eq_zero, normSq_gauss, h0]; simp
    · rw [normSq_gauss]; have : w.re ^ 2 + w.im ^ 2 = 1 := by omega
      rw [this]; simp
  · right
    refine ⟨?_, ?_⟩
    · rw [normSq_gauss, h1]; simp
    · have : w.re ^ 2 + w.im ^ 2 = 0 := by omega
      rw [← Complex.normSq_eq_zero, normSq_gauss, this]; simp

/-- A complex number of squared size one has size one. -/
theorem norm_of_normSq_one (c : ℂ) (h : Complex.normSq c = 1) : ‖c‖ = 1 := by
  rw [Complex.normSq_eq_norm_sq] at h
  have h0 : 0 ≤ ‖c‖ := norm_nonneg c
  nlinarith [sq_nonneg (‖c‖ - 1), sq_nonneg (‖c‖ + 1)]

/-- A unitary two by two matrix of Gaussian numbers is a unit times a turn about the third axis, or a unit times the
exchange of the two parts after such a turn. -/
theorem gauss_unitary (T : M2) (hG : ∀ i j, ∃ z : GaussianInt, T i j = GaussianInt.toComplex z) (hT : Tᴴ * T = 1) :
    ∃ c γ : ℂ, ‖c‖ = 1 ∧ ‖γ‖ = 1 ∧ (T = c • D γ ∨ T = c • (swapSides * D γ)) := by
  obtain ⟨z00, h00⟩ := hG 0 0
  obtain ⟨z01, h01⟩ := hG 0 1
  obtain ⟨z10, h10⟩ := hG 1 0
  obtain ⟨z11, h11⟩ := hG 1 1
  have e00 := congrFun (congrFun hT 0) 0
  have e01 := congrFun (congrFun hT 0) 1
  have e11 := congrFun (congrFun hT 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, RCLike.star_def, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide)] at e00 e01 e11
  have n0 : Complex.normSq (T 0 0) + Complex.normSq (T 1 0) = 1 := by
    have := congrArg Complex.re e00
    simpa [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply] using this
  have n1 : Complex.normSq (T 0 1) + Complex.normSq (T 1 1) = 1 := by
    have := congrArg Complex.re e11
    simpa [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply] using this
  rw [h00, h10] at n0
  rw [h01, h11] at n1
  rcases gauss_pair z00 z10 n0 with ⟨ha, hc⟩ | ⟨ha, hc⟩
  · -- T 0 0 = 0: the exchange
    rw [← h00] at ha
    rw [← h10] at hc
    have hc0 : T 1 0 ≠ 0 := by intro h; rw [h] at hc; simp at hc
    have hd : T 1 1 = 0 := by
      rw [ha] at e01; simp at e01
      rcases e01 with h | h
      · exact absurd h hc0
      · exact h
    rw [h11] at hd
    rcases gauss_pair z01 z11 n1 with ⟨hb, -⟩ | ⟨hb, -⟩
    · exfalso; rw [hd] at n1; rw [hb] at n1; simp at n1
    · rw [← h01] at hb
      refine ⟨T 1 0, T 0 1 / T 1 0, norm_of_normSq_one _ hc, ?_, Or.inr ?_⟩
      · rw [norm_div, norm_of_normSq_one _ hb, norm_of_normSq_one _ hc, div_one]
      · rw [← h11] at hd
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [swapSides, D, ha, hd, mul_div_cancel₀ _ hc0]
  · rw [← h00] at ha
    rw [← h10] at hc
    have ha0 : T 0 0 ≠ 0 := by intro h; rw [h] at ha; simp at ha
    have hb : T 0 1 = 0 := by
      rw [hc] at e01; simp at e01
      rcases e01 with h | h
      · exact absurd h ha0
      · exact h
    rw [h01] at hb
    rcases gauss_pair z01 z11 n1 with ⟨-, hd⟩ | ⟨hb', -⟩
    · rw [← h11] at hd
      refine ⟨T 0 0, T 1 1 / T 0 0, norm_of_normSq_one _ ha, ?_, Or.inl ?_⟩
      · rw [norm_div, norm_of_normSq_one _ hd, norm_of_normSq_one _ ha, div_one]
      · rw [← h01] at hb
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [D, hb, hc, mul_div_cancel₀ _ ha0]
    · exfalso; rw [hb] at hb'; simp at hb'


open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterWord APFOne.QuarterRaw

/-- Each of a raw number's two complex parts is a Gaussian number. -/
theorem cpart_gauss (b : Bool) (q : Num4) : ∃ z : GaussianInt, APFBridge.cpart b q = GaussianInt.toComplex z := by
  cases b
  · refine ⟨⟨q.y, q.z⟩, ?_⟩
    apply Complex.ext <;> simp [APFBridge.cpart, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
  · refine ⟨⟨q.r, q.x⟩, ?_⟩
    apply Complex.ext <;> simp [APFBridge.cpart, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]

/-- Every entry of a branch map read from the world's runs is a Gaussian number. -/
theorem branchMap_gauss (run : Num4 → APFPaper6.TwoWaysGrid.JField) (q1 q2 : V3) (s2 : Bool) (i j : Fin 2) :
    ∃ z : GaussianInt, branchMap run q1 q2 s2 i j = GaussianInt.toComplex z := by
  fin_cases i <;> fin_cases j <;> simp [branchMap] <;> exact cpart_gauss _ _

/-- So is every entry of a branch map with the second way carrying. -/
theorem branchMapSecond_gauss (run : Num4 → APFPaper6.TwoWaysGrid.JField) (qp qc : V3) (s1 : Bool) (i j : Fin 2) :
    ∃ z : GaussianInt, branchMapSecond run qp qc s1 i j = GaussianInt.toComplex z := by
  fin_cases i <;> fin_cases j <;> simp [branchMapSecond] <;> exact cpart_gauss _ _

/-- Every entry of each of the quarter word's 32 maps is a Gaussian number. -/
theorem quarterK1_gauss (c : Fin 3) (p : V3) (w : Num4) (j : Fin 32) (a b : Fin 2) :
    ∃ z : GaussianInt, quarterK1 c p w j a b = GaussianInt.toComplex z := by
  unfold quarterK1
  split_ifs
  · exact branchMap_gauss _ _ _ _ a b
  · exact branchMapSecond_gauss _ _ _ _ a b

/-- So is every entry of the table at each class place. -/
theorem qwKtab_gauss (c : Fin 3) (x y : ℤ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (j : Fin 32) (a b : Fin 2) :
    ∃ z : GaussianInt, qwKtab c x y j a b = GaussianInt.toComplex z := by
  rw [← quarterK1_class c x y hx hy j]
  exact quarterK1_gauss _ _ _ _ a b


open APFProc.Trees in
/-- At every situation, whichever way carries, the quarter word's raw instrument has the quarter turn's shape as
channels, with each miss a forty-eighth of a turn's channel, or of the exchange after a turn. -/
theorem quarterRaw_chan_shape (s : Sit) :
    ∃ (m m' : ℕ) (e : Fin (quarterRaw s).n ≃ Fin m ⊕ Fin m') (Q : M2)
      (wS : Fin m → ℝ) (α β : Fin m → ℂ) (wM : Fin m' → ℝ) (γ : Fin m' → ℂ) (P : Fin m' → M2),
      Qᴴ * Q = 1 ∧ Complex.normSq (Q 0 0) = 1 / 2 ∧ Complex.normSq (Q 0 1) = 1 / 2 ∧
      (∀ i, 0 ≤ wS i) ∧ (∀ i, 0 ≤ wM i) ∧ 2 / 3 ≤ ∑ i, wS i ∧ ∑ i, wS i + ∑ i, wM i = 1 ∧
      (∀ i, ‖α i‖ = 1) ∧ (∀ i, β i = 1 ∨ β i = -1) ∧ (∀ i, ‖γ i‖ = 1) ∧
      (∀ i, P i = D (γ i) ∨ P i = swapSides * D (γ i)) ∧
      (∀ i ρ, ad ((quarterRaw s).K (e.symm (Sum.inl i))) ρ = ((wS i : ℝ) : ℂ) • ad (D (α i) * Q * D (β i)) ρ) ∧
      (∀ i ρ, ad ((quarterRaw s).K (e.symm (Sum.inr i))) ρ = ((wM i : ℝ) : ℂ) • ad (P i) ρ) := by
  obtain ⟨mm, hm⟩ := quarterRaw_K s
  have hx := Int.emod_two_eq_zero_or_one s.2.2.x
  have hy := Int.emod_two_eq_zero_or_one s.2.2.y
  obtain ⟨R, κ, α, β, hT, hκ, hα, hβ, hM, hR, hR0, hR1⟩ := qwKtab_fit s.2.1 (s.2.2.x % 2) (s.2.2.y % 2) hx hy
  have hmiss : ∀ i : Fin 16, ∃ c γ : ℂ, ‖c‖ = 1 ∧ ‖γ‖ = 1 ∧
      (qwKtab s.2.1 (s.2.2.x % 2) (s.2.2.y % 2) (Fin.natAdd 16 i) = c • D γ ∨
        qwKtab s.2.1 (s.2.2.x % 2) (s.2.2.y % 2) (Fin.natAdd 16 i) = c • (swapSides * D γ)) := fun i =>
    gauss_unitary _ (fun a b => qwKtab_gauss _ _ _ hx hy _ a b) (hM i)
  choose cm γ hcm hγ hP using hmiss
  have h48 := normSq_scale' 48 (by norm_num)
  have h2 := normSq_scale' 2 (by norm_num)
  have hne := scale_ne_zero 2 (by norm_num)
  refine ⟨16, 16, (finSumFinEquiv (m := 16) (n := 16)).symm, scale 2 • R, fun _ => 1 / 24, α, β, fun _ => 1 / 48,
    γ, fun i => if qwKtab s.2.1 (s.2.2.x % 2) (s.2.2.y % 2) (Fin.natAdd 16 i) = cm i • D (γ i) then D (γ i)
      else swapSides * D (γ i), ?_, ?_, ?_, fun _ => by norm_num, fun _ => by norm_num, ?_, ?_, hα, hβ, hγ, ?_, ?_, ?_⟩
  · rw [APFSib.WorldInst.smul_ct_mul_self, h2, hR, smul_smul]
    norm_num
  · rw [Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, h2, hR0]
    norm_num
  · rw [Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, h2, hR1]
    norm_num
  · simp
    norm_num
  · simp
    norm_num
  · intro i
    dsimp only
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro i ρ
    change ad ((quarterRaw s).K (Fin.castAdd 16 i)) ρ = _
    rw [hm, hT i]
    have hV : D (α i) * R * D (β i) = (scale 2)⁻¹ • (D (α i) * (scale 2 • R) * D (β i)) := by
      rw [D_smul_mid, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [hV, smul_smul, smul_smul, smul_smul, ad_scalar_smul]
    congr 1
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul, h48, APFSib.WorldInst.normSq_I_pow, hκ,
      Complex.normSq_inv, h2]
    norm_num
  · intro i ρ
    change ad ((quarterRaw s).K (Fin.natAdd 16 i)) ρ = _
    rw [hm]
    have hcn : Complex.normSq (cm i) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hcm i]; norm_num
    dsimp only
    split_ifs with hh
    · rw [hh, smul_smul, smul_smul, ad_scalar_smul]
      congr 1
      rw [Complex.normSq_mul, Complex.normSq_mul, h48, APFSib.WorldInst.normSq_I_pow, hcn]
      norm_num
    · have hh' : qwKtab s.2.1 (s.2.2.x % 2) (s.2.2.y % 2) (Fin.natAdd 16 i) = cm i • (swapSides * D (γ i)) :=
        (hP i).resolve_left hh
      rw [hh', smul_smul, smul_smul, ad_scalar_smul]
      congr 1
      rw [Complex.normSq_mul, Complex.normSq_mul, h48, APFSib.WorldInst.normSq_I_pow, hcn]
      norm_num


open APFSib.WorldClosure APFSib.WeakGadget APFBridge in
/-- The one world's four instruments at every situation: the fragment of their labelled trees meets the closure
reading, and their process trees come near every unitary as channels. -/
theorem the_one_worlds_four_instruments_meet_the_closure_reading_and_their_process_trees_come_near_every_unitary :
    ∃ sem : (s : Sit) → Fin 4 → APFSib.Fragment.Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) ∧
      (∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = worldWeak s) ∧
      (∀ s0 : Sit, ∃ R : APFTarget.SoundRep (APFSib.Measure.ltreeFragment (fun _ => Fin 4) sem s0), R.n = 2 ∧
        APFTarget.KSaturationClosure R) ∧
      ∀ (s : Sit) (M : M2), Mᴴ * M = 1 → ∀ ε : ℝ, 0 < ε →
        ∃ t : APFProc.Trees.PTree (fun _ => Fin 4) sem s, NearC ε (APFProc.Trees.act t) (ad M) := by
  refine ⟨fun s => ![
      ⟨(gadgetRaw (gAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2)
          (scale (gTotal s)) s).n,
        (gadgetRaw (gAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2)
          (scale (gTotal s)) s).K,
        (gadgetRaw (gAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2)
          (scale (gTotal s)) s).next,
        gadget_complete _ _ _ _ _ _ (normSq_scale _ (gTotal_pos s))⟩,
      ⟨(xreadRaw (s.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (qAxis s.2.1)
          (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2 (readCoin s.2.1 s.2.2) (scale 8)
          (fun q => (s.1, s.2.1 + 1, q))).n,
        (xreadRaw (s.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (qAxis s.2.1)
          (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2 (readCoin s.2.1 s.2.2) (scale 8)
          (fun q => (s.1, s.2.1 + 1, q))).K,
        (xreadRaw (s.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (qAxis s.2.1)
          (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2 (readCoin s.2.1 s.2.2) (scale 8)
          (fun q => (s.1, s.2.1 + 1, q))).next,
        xread_complete _ _ _ _ _ _ _ _ (readCoin_fit s.2.1 s.2.2).1 (readCoin_fit s.2.1 s.2.2).2.1
          (normSq_scale 8 (by norm_num))⟩,
      ⟨(quarterRaw s).n, (quarterRaw s).K, (quarterRaw s).next, quarterRaw_sum s⟩,
      ⟨(gadgetRaw (wAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (wAxis s.2.1)) s.2.2 (weakCoin s.2.1 s.2.2)
          (scale (wTotal s)) s).n,
        (gadgetRaw (wAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (wAxis s.2.1)) s.2.2 (weakCoin s.2.1 s.2.2)
          (scale (wTotal s)) s).K,
        (gadgetRaw (wAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (wAxis s.2.1)) s.2.2 (weakCoin s.2.1 s.2.2)
          (scale (wTotal s)) s).next,
        gadget_complete _ _ _ _ _ _ (normSq_scale _ (wTotal_pos s))⟩],
    fun s => (worldGadget_eq s).symm, fun s => (worldXread_eq s).symm, fun _ => rfl,
    fun s => (worldWeak_eq s).symm, ?_, ?_⟩

  · intro s0
    refine the_fragment_of_labelled_trees_of_the_four_shapes_has_a_sound_representation_meeting_the_closure_reading
      (2 / 3) (by norm_num) ?_ ?_ ?_ ?_ s0
    · intro s
      obtain ⟨hA, hB, hAB, hfree⟩ := gadgetCoin_fit s.2.1 s.2.2
      obtain ⟨wt, u, j0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := gadget_turn_shape (gAxis s.2.1)
        (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2) (scale (gTotal s)) s hA hB hAB
        hfree (normSq_scale _ (gTotal_pos s))
      exact ⟨0, wt, u, j0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    · intro s
      obtain ⟨hA, hB, hv⟩ := readCoin_fit s.2.1 s.2.2
      obtain ⟨v, wR, pos, x, h1, h2, h3, h4, h5, h6⟩ := xread_reading_shape (s.2.1 + 1) (qAxis s.2.1)
        (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2
        (readCoin s.2.1 s.2.2) (scale 8) (fun q => (s.1, s.2.1 + 1, q)) hA hB hv (normSq_scale 8 (by norm_num))
      exact ⟨1, v, wR, pos, x, h1, h2, h3, h4, h5, h6⟩
    · intro s
      obtain ⟨m, m', e, Qm, wS, α, β, wM, Wm, h⟩ := quarterRaw_shape s
      exact ⟨2, m, m', e, Qm, wS, α, β, wM, Wm, h⟩
    · intro s
      obtain ⟨w', θ, b, h1, h2, h3, h4, h5⟩ := world_weak_has_the_weak_shape s
      exact ⟨3, w', θ, b, h1, h2, h3, h4, h5⟩
  · intro s M hM ε hε
    refine APFProc.Trees.every_unitary_is_approached_by_a_process_tree (2 / 3) (by norm_num) ?_ ?_ s M hM ε hε
    · intro s
      obtain ⟨hA, hB, hAB, hfree⟩ := gadgetCoin_fit s.2.1 s.2.2
      obtain ⟨wt, u, j0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := gadget_turn_shape (gAxis s.2.1)
        (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2) (scale (gTotal s)) s hA hB hAB
        hfree (normSq_scale _ (gTotal_pos s))
      exact ⟨0, wt, u, j0, h1, h2, h3, h4, h5, h6, h7, fun j ρ => ad_of_sandwich _ _ _ (h8 j) ρ⟩
    · intro s
      obtain ⟨m, m', e, Q, wS, α, β, wM, γ, P, h⟩ := quarterRaw_chan_shape s
      exact ⟨2, m, m', e, Q, wS, α, β, wM, γ, P, h⟩

end APFOne.WorldProc
