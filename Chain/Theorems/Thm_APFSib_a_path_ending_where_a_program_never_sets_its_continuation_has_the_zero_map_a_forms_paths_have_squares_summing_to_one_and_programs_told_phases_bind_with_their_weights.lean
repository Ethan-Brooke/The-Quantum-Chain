/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_a_path_ending_where_a_program_never_sets_its_continuation_has_the_zero_map_a_forms_paths_have_squares_summing_to_one_and_programs_told_phases_bind_with_their_weights
title: A path that ends where a program never sets its continuation has the zero map; the maps of a form's paths
 have squares summing to one; and programs told phases bind with their weights
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 17:30 Pacific: "OK, good proceed. Let's get after it goes as far as you can."; 18:12:
 "Try harder". This seat's helper programs and their forms (APFSib.HelperProg, APFSib.HelperProgThm, row 203), its
 resource world (leaves_sum_oneM, jsem4_complete, onWay4_zero, kron_mulG) and this pass's leaf sums
 (APFSib.HeldOfThm.sum_step). The builder's sw_nonneg (APFOne.ChainThm).
status: THEOREMS, for any world of two carriers and two helpers whose meetings are read.
statement:
 1. only_mono, only_ret, only_act, only_meet, only_bind: where a program sets its continuation, through its acts,
    meetings and binds.
 2. diag_weight_lt, diagWeight_one_kron, diagWeight_act, frob_nonneg, frob_zero: the weights used below.
 3. a_path_ending_where_the_continuation_is_never_set_has_the_zero_map: where at every situation some act on a
    number has a branch taking a side to the other, a path of a form that ends where the program never sets its
    continuation has the zero map.
 4. the_maps_of_a_forms_paths_have_squares_summing_to_one.
 5. final_ret_none, final_bind: a program whose good paths weigh at least w1, then at each end a program told phases
    with weight at least w2 after every good path whose map is not nought, is final with weight w1 w2.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_every_gate_tree_of_the_read_world_is_one_of_the_held_world_so_for_the_one_world_given_the_prep_the_held_worlds_joint_fragment_meets_KProcessUnitary
import Theorems.Thm_APFSib_helper_programs_have_a_form_at_each_situation_through_their_acts_meetings_and_binds_and_forms_at_every_situation_give_prep_its_decomposition

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.ResWorldThm APFSib.CZResource APFSib.ResRetry
  APFSib.HelperProg APFSib.HelperProgThm APFSib.PrepProg APFSib.HeldOfThm

namespace APFSib.ProgThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

section OnlyAt

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool}

theorem only_mono {T : Type} (P : HProg sem meets T) (s : Fin 4 → S) (Q Q' : (Fin 4 → S) → Prop)
    (h : OnlyAt P s Q) (hQ : ∀ s', Q s' → Q' s') : OnlyAt P s Q' :=
  fun k k' hk => h k k' (fun t s' hq => hk t s' (hQ s' hq))

theorem only_ret {T : Type} (t : T) (s : Fin 4 → S) (Q : (Fin 4 → S) → Prop) (h : Q s) :
    OnlyAt (hret (sem := sem) (meets := meets) t) s Q :=
  fun _ _ hk => hk t s h

theorem only_act {T : Type} (i : Fin 4) (a : ∀ s : Fin 4 → S, A (s i))
    (cont : ∀ (s : Fin 4 → S), Fin (sem (s i) (a s)).n → HProg sem meets T) (s : Fin 4 → S)
    (Q : (Fin 4 → S) → Prop)
    (h : ∀ j, OnlyAt (cont s j) (Function.update s i ((sem (s i) (a s)).next j)) Q) :
    OnlyAt (hact i a cont) s Q := by
  intro k k' hk
  show TreeM.step s (Sum.inl ⟨i, a s⟩) (fun j => cont s j k _) = TreeM.step s (Sum.inl ⟨i, a s⟩) (fun j => cont s j k' _)
  congr 1
  funext j
  exact h j k k' hk

theorem only_meet {T : Type} (cont : (Fin 4 → S) → Fin 2 → HProg sem meets T) (fail : T) (s : Fin 4 → S)
    (Q : (Fin 4 → S) → Prop) (h1 : meets (s 2) (s 3) = true → ∀ r, OnlyAt (cont s r) s Q)
    (h2 : ¬ meets (s 2) (s 3) = true → Q s) : OnlyAt (hmeet cont fail) s Q := by
  intro k k' hk
  unfold hmeet
  by_cases h : meets (s 2) (s 3) = true
  · rw [dif_pos h, dif_pos h]
    congr 1
    funext r
    exact h1 h r k k' hk
  · rw [dif_neg h, dif_neg h]
    exact hk fail s (h2 h)

theorem only_bind {T T' : Type} (P : HProg sem meets T) (R : T → HProg sem meets T') (s : Fin 4 → S)
    (Q1 Q : (Fin 4 → S) → Prop) (hP : OnlyAt P s Q1) (hR : ∀ t s', Q1 s' → OnlyAt (R t) s' Q) :
    OnlyAt (hbind P R) s Q :=
  fun k k' hk => hP _ _ (fun t s' hq => hR t s' hq k k' hk)

end OnlyAt

section Weights

theorem star_mul_self_re (z : ℂ) : (star z * z).re = Complex.normSq z := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

/-- Maps on a number whose squares sum to one, one of them taking a side to the other, weigh less than two on the
entries that keep the sides. -/
theorem diag_weight_lt {n : ℕ} (Z : Fin n → M2) (hZ : ∑ j, (Z j)ᴴ * Z j = 1) (j0 : Fin n)
    (h : Z j0 0 1 ≠ 0 ∨ Z j0 1 0 ≠ 0) :
    ∑ j, (Complex.normSq (Z j 0 0) + Complex.normSq (Z j 1 1)) < 2 := by
  have e00 : ∑ j, (Complex.normSq (Z j 0 0) + Complex.normSq (Z j 1 0)) = 1 := by
    have h0 := congrFun (congrFun hZ 0) 0
    rw [Matrix.sum_apply] at h0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h0
    have hr := congrArg Complex.re h0
    rw [Complex.re_sum] at hr
    simp only [Complex.add_re, Complex.one_re, star_mul_self_re] at hr
    exact hr
  have e11 : ∑ j, (Complex.normSq (Z j 0 1) + Complex.normSq (Z j 1 1)) = 1 := by
    have h0 := congrFun (congrFun hZ 1) 1
    rw [Matrix.sum_apply] at h0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h0
    have hr := congrArg Complex.re h0
    rw [Complex.re_sum] at hr
    simp only [Complex.add_re, Complex.one_re, star_mul_self_re] at hr
    exact hr
  have hpos : 0 < ∑ j, (Complex.normSq (Z j 1 0) + Complex.normSq (Z j 0 1)) := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j => Complex.normSq (Z j 1 0) + Complex.normSq (Z j 0 1))
      (fun j _ => add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Finset.mem_univ j0))
    rcases h with h | h
    · have := Complex.normSq_pos.mpr h
      have := Complex.normSq_nonneg (Z j0 1 0)
      linarith
    · have := Complex.normSq_pos.mpr h
      have := Complex.normSq_nonneg (Z j0 0 1)
      linarith
  have e : ∑ j, (Complex.normSq (Z j 0 0) + Complex.normSq (Z j 1 1)) +
      ∑ j, (Complex.normSq (Z j 1 0) + Complex.normSq (Z j 0 1)) = 2 := by
    rw [← Finset.sum_add_distrib]
    calc ∑ j, (Complex.normSq (Z j 0 0) + Complex.normSq (Z j 1 1) +
          (Complex.normSq (Z j 1 0) + Complex.normSq (Z j 0 1)))
        = ∑ j, ((Complex.normSq (Z j 0 0) + Complex.normSq (Z j 1 0)) +
          (Complex.normSq (Z j 0 1) + Complex.normSq (Z j 1 1))) := Finset.sum_congr rfl (fun j _ => by ring)
      _ = 2 := by rw [Finset.sum_add_distrib, e00, e11]; norm_num
  linarith

theorem diagWeight_one_kron (K : M4) : diagWeight (APFTarget.kron (1 : M4) K) = 4 * frob K := by
  unfold diagWeight frob
  simp only [APFTarget.kron, Matrix.one_apply_eq, one_mul]
  rw [Finset.sum_const, Finset.card_univ]
  simp

theorem diagWeight_act (Z : M2) (K : M4) :
    diagWeight (onWay4 0 Z * APFTarget.kron (1 : M4) K) =
      2 * (Complex.normSq (Z 0 0) + Complex.normSq (Z 1 1)) * frob K := by
  rw [onWay4_zero, kron_mulG, Matrix.mul_one, Matrix.one_mul]
  unfold diagWeight frob
  simp only [APFTarget.kron, Matrix.one_apply_eq, mul_one, Complex.normSq_mul]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, ← Finset.mul_sum]
  ring

theorem frob_nonneg (K : M4) : 0 ≤ frob K :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))

theorem frob_zero (K : M4) (h : frob K = 0) : K = 0 := by
  ext a b
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
    Finset.sum_nonneg (fun b _ => Complex.normSq_nonneg (K a b)))).mp h a (Finset.mem_univ a)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => Complex.normSq_nonneg (K a b))).mp h1 b (Finset.mem_univ b)
  exact Complex.normSq_eq_zero.mp h2

end Weights

section Forms

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool}

theorem sum_done {β : Type} [AddCommMonoid β] (s' : Fin 4 → S) (F : Matrix W4 W4 ℂ → β) :
    ∑ l : Fin (leafNM (TreeM.done (B := JAct4 A meets) (isem := jsem4 sem meets) s')),
      F (leafKM (TreeM.done (B := JAct4 A meets) (isem := jsem4 sem meets) s') l) = F 1 := by
  show ∑ _l : Fin 1, F 1 = F 1
  simp

theorem sum_one_step {β : Type} [AddCommMonoid β] (s' : Fin 4 → S) (b : JAct4 A meets s') (F : Matrix W4 W4 ℂ → β) :
    ∑ l, F (leafKM (TreeM.step (isem := jsem4 sem meets) s' b (fun _ => TreeM.done _)) l) =
      ∑ j, F (1 * (jsem4 sem meets s' b).K j) :=
  (sum_step (isem := jsem4 sem meets) s' b (fun _ => TreeM.done _) (fun M _ => F M)).trans
    (Finset.sum_congr rfl (fun j _ => sum_done (sem := sem) (meets := meets) _ (fun M => F (M * (jsem4 sem meets s' b).K j))))

/-- **A path that ends where the program never sets its continuation has the zero map.** Where at every situation
some act on a number has a branch taking a side to the other: if, from `s`, a program sets its continuation only at
ends where `Q` holds, every path of a form of it that ends where `Q` fails has the zero map. -/
theorem a_path_ending_where_the_continuation_is_never_set_has_the_zero_map
    (hoff : ∀ x : S, ∃ (a : A x) (j : Fin (sem x a).n), (sem x a).K j 0 1 ≠ 0 ∨ (sem x a).K j 1 0 ≠ 0)
    {T : Type} (P : HProg sem meets T) (s : Fin 4 → S) (ι : Type) [Fintype ι] (tag : ι → T)
    (endS : ι → Fin 4 → S) (K : ι → M4) (hP : PFormAt P s ι tag endS K) (Q : (Fin 4 → S) → Prop)
    (hQ : OnlyAt P s Q) : ∀ p, ¬ Q (endS p) → K p = 0 := by
  classical
  choose a0 j0 hj0 using hoff
  obtain ⟨k2, hk2⟩ : ∃ k2 : T → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s, ∀ t s', k2 t s' =
      if Q s' then TreeM.done s' else TreeM.step s' (Sum.inl ⟨0, a0 (s' 0)⟩) (fun _ => TreeM.done _) :=
    ⟨fun _ s' => if Q s' then TreeM.done s' else TreeM.step s' (Sum.inl ⟨0, a0 (s' 0)⟩) (fun _ => TreeM.done _),
      fun _ _ => rfl⟩
  have e12 : P (fun _ s' => TreeM.done s') s = P k2 s := hQ _ _ (fun t s' hq => by rw [hk2, if_pos hq])
  have E1 := hP.1 (fun _ s' => TreeM.done s') (fun M => Matrix.of fun _ _ : Fin 2 × Fin 2 => ((diagWeight M : ℝ) : ℂ))
  have E2 := hP.1 k2 (fun M => Matrix.of fun _ _ : Fin 2 × Fin 2 => ((diagWeight M : ℝ) : ℂ))
  rw [e12] at E1
  have E := E1.symm.trans E2
  have L : ∀ p, (∑ l' : Fin (leafNM (TreeM.done (B := JAct4 A meets) (isem := jsem4 sem meets) (endS p))),
      (Matrix.of fun _ _ : Fin 2 × Fin 2 => ((diagWeight (leafKM (TreeM.done (B := JAct4 A meets)
        (isem := jsem4 sem meets) (endS p)) l' * APFTarget.kron (1 : M4) (K p)) : ℝ) : ℂ)) : M4) =
      Matrix.of fun _ _ => ((4 * frob (K p) : ℝ) : ℂ) := fun p => by
    rw [sum_done (sem := sem) (meets := meets) (endS p)
      (fun M => (Matrix.of fun _ _ : Fin 2 × Fin 2 => ((diagWeight (M * APFTarget.kron (1 : M4) (K p)) : ℝ) : ℂ) : M4)),
      Matrix.one_mul, diagWeight_one_kron]
  have Rr : ∀ p, (∑ l' : Fin (leafNM (k2 (tag p) (endS p))),
      (Matrix.of fun _ _ : Fin 2 × Fin 2 => ((diagWeight (leafKM (k2 (tag p) (endS p)) l' *
        APFTarget.kron (1 : M4) (K p)) : ℝ) : ℂ) : M4)) =
      Matrix.of fun _ _ => (((if Q (endS p) then 4 * frob (K p) else
        ∑ j, 2 * (Complex.normSq ((sem (endS p 0) (a0 (endS p 0))).K j 0 0) +
          Complex.normSq ((sem (endS p 0) (a0 (endS p 0))).K j 1 1)) * frob (K p)) : ℝ) : ℂ) := fun p => by
    rw [hk2]
    by_cases hq : Q (endS p)
    · rw [if_pos hq, if_pos hq]
      exact L p
    · rw [if_neg hq, if_neg hq, sum_one_step (sem := sem) (meets := meets) (endS p) (Sum.inl ⟨0, a0 (endS p 0)⟩)
        (fun M => (Matrix.of fun _ _ : Fin 2 × Fin 2 => ((diagWeight (M * APFTarget.kron (1 : M4) (K p)) : ℝ) : ℂ) : M4))]
      ext a b
      rw [Matrix.sum_apply]
      simp only [Matrix.of_apply, Matrix.one_mul]
      rw [← Complex.ofReal_sum]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => diagWeight_act _ _)
  simp only [L] at E
  rw [Finset.sum_congr rfl (fun p _ => Rr p)] at E
  have E0 := congrFun (congrFun E (0, 0)) (0, 0)
  rw [Matrix.sum_apply, Matrix.sum_apply] at E0
  simp only [Matrix.of_apply] at E0
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum] at E0
  have Er : ∑ p, 4 * frob (K p) = ∑ p, (if Q (endS p) then 4 * frob (K p) else
      ∑ j, 2 * (Complex.normSq ((sem (endS p 0) (a0 (endS p 0))).K j 0 0) +
        Complex.normSq ((sem (endS p 0) (a0 (endS p 0))).K j 1 1)) * frob (K p)) := Complex.ofReal_injective E0
  have hlt : ∀ x : S, ∑ j, (Complex.normSq ((sem x (a0 x)).K j 0 0) + Complex.normSq ((sem x (a0 x)).K j 1 1)) < 2 :=
    fun x => diag_weight_lt _ (sem x (a0 x)).sum_one (j0 x) (hj0 x)
  have hz : ∑ p, (if Q (endS p) then 0 else
      (4 - 2 * ∑ j, (Complex.normSq ((sem (endS p 0) (a0 (endS p 0))).K j 0 0) +
        Complex.normSq ((sem (endS p 0) (a0 (endS p 0))).K j 1 1))) * frob (K p)) = 0 := by
    have : ∑ p, (if Q (endS p) then 0 else
        (4 - 2 * ∑ j, (Complex.normSq ((sem (endS p 0) (a0 (endS p 0))).K j 0 0) +
          Complex.normSq ((sem (endS p 0) (a0 (endS p 0))).K j 1 1))) * frob (K p)) =
        ∑ p, 4 * frob (K p) - ∑ p, (if Q (endS p) then 4 * frob (K p) else
          ∑ j, 2 * (Complex.normSq ((sem (endS p 0) (a0 (endS p 0))).K j 0 0) +
            Complex.normSq ((sem (endS p 0) (a0 (endS p 0))).K j 1 1)) * frob (K p)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      split_ifs
      · ring
      · rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
    rw [this, ← Er, sub_self]
  intro p hp
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => by
    split_ifs
    · exact le_refl 0
    · exact mul_nonneg (by linarith [hlt (endS p 0)]) (frob_nonneg _))).mp hz p (Finset.mem_univ p)
  rw [if_neg hp] at hterm
  have hc : 0 < 4 - 2 * ∑ j, (Complex.normSq ((sem (endS p 0) (a0 (endS p 0))).K j 0 0) +
      Complex.normSq ((sem (endS p 0) (a0 (endS p 0))).K j 1 1)) := by linarith [hlt (endS p 0)]
  exact frob_zero _ ((mul_eq_zero.mp hterm).resolve_left (ne_of_gt hc))

/-- **The maps of a form's paths have squares summing to one.** -/
theorem the_maps_of_a_forms_paths_have_squares_summing_to_one {T : Type} (P : HProg sem meets T) (s : Fin 4 → S)
    (ι : Type) [Fintype ι] (tag : ι → T) (endS : ι → Fin 4 → S) (K : ι → M4) (hP : PFormAt P s ι tag endS K) :
    ∑ p, (K p)ᴴ * K p = 1 := by
  have E := hP.1 (fun _ s' => TreeM.done s')
    (fun M => (1 / 4 : ℂ) • (Matrix.of fun h h' : Fin 2 × Fin 2 => ∑ c : Fin 2 × Fin 2, (Mᴴ * M) (c, h) (c, h') : M4))
  have hL : ∑ l, (1 / 4 : ℂ) • (Matrix.of fun h h' : Fin 2 × Fin 2 => ∑ c : Fin 2 × Fin 2,
      ((leafKM (P (fun _ s' => TreeM.done s') s) l)ᴴ * leafKM (P (fun _ s' => TreeM.done s') s) l) (c, h) (c, h') : M4) =
      1 := by
    have hs := leaves_sum_oneM (fun s a => jsem4_complete sem meets s a) (P (fun _ s' => TreeM.done s') s)
    ext h h'
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have : ∀ c : Fin 2 × Fin 2, ∑ l, ((leafKM (P (fun _ s' => TreeM.done s') s) l)ᴴ *
        leafKM (P (fun _ s' => TreeM.done s') s) l) (c, h) (c, h') = (1 : Matrix W4 W4 ℂ) (c, h) (c, h') := fun c => by
      rw [← hs, Matrix.sum_apply]
    rw [Finset.sum_congr rfl (fun c _ => this c)]
    by_cases hh : h = h'
    · subst hh
      simp
    · have : ∀ c : Fin 2 × Fin 2, (1 : Matrix W4 W4 ℂ) (c, h) (c, h') = 0 :=
        fun c => Matrix.one_apply_ne (fun e => hh (congrArg Prod.snd e))
      simp [this, hh]
  rw [hL] at E
  rw [E]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [sum_done (sem := sem) (meets := meets) (endS p) (fun M => (1 / 4 : ℂ) • (Matrix.of fun h h' : Fin 2 × Fin 2 =>
    ∑ c : Fin 2 × Fin 2, ((M * APFTarget.kron (1 : M4) (K p))ᴴ * (M * APFTarget.kron (1 : M4) (K p))) (c, h) (c, h') : M4)),
    Matrix.one_mul]
  have hk : (APFTarget.kron (1 : M4) (K p))ᴴ * APFTarget.kron (1 : M4) (K p) = APFTarget.kron (1 : M4) ((K p)ᴴ * K p) := by
    have : (APFTarget.kron (1 : M4) (K p))ᴴ = APFTarget.kron (1 : M4) (K p)ᴴ := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp only [Matrix.conjTranspose_apply, APFTarget.kron, Matrix.one_apply, star_mul']
      by_cases hac : a = c
      · subst hac; simp
      · simp [hac, Ne.symm hac]
    rw [this, kron_mulG, Matrix.one_mul]
  rw [hk]
  ext h h'
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, APFTarget.kron, Matrix.one_apply_eq, one_mul]
  rw [Finset.sum_const, Finset.card_univ]
  simp

end Forms

section Final

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool}

theorem sw_zero_vec : startWeight (0 : Fin 2 × Fin 2 → ℂ) = 0 := by
  unfold startWeight
  simp

theorem final_ret_none (s : Fin 4 → S) (V : (Fin 2 × Fin 2 → ℂ) → Prop) :
    FinalOn (hret (sem := sem) (meets := meets) (none : Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)))) s 0 V :=
  ⟨Unit, inferInstance, fun _ => none, fun _ => s, fun _ => 1, form_ret none s, fun _ => ⟨rfl, rfl⟩,
    fun _ h hh => by simp at hh, fun v _ => by simp⟩

/-- **A program, then at each end a program told phases.** If the first has a form from `s` whose carriers stay and
whose good paths weigh at least w1 of every start in `V`, and what follows each path is final on what the path makes
of `V`, with weight at least w2 after every good path whose map is not nought, the two together are final on `V` with
weight w1 w2. -/
theorem final_bind {T1 : Type} (P : HProg sem meets T1)
    (R : T1 → HProg sem meets (Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)))) (s : Fin 4 → S) (ι : Type) [Fintype ι]
    (tag : ι → T1) (endS : ι → Fin 4 → S) (K : ι → M4) (hP : PFormAt P s ι tag endS K)
    (hE : ∀ p, endS p 0 = s 0 ∧ endS p 1 = s 1) (V : (Fin 2 × Fin 2 → ℂ) → Prop)
    (Vp : ι → (Fin 2 × Fin 2 → ℂ) → Prop) (hV : ∀ p v, V v → Vp p (K p *ᵥ v))
    (g : ι → Prop) [DecidablePred g] (w1 w2 : ℝ) (hw2 : 0 ≤ w2)
    (hW : ∀ v, V v → w1 * startWeight v ≤ ∑ p, if g p then startWeight (K p *ᵥ v) else 0)
    (hR : ∀ p, ∃ w : ℝ, 0 ≤ w ∧ (g p → w2 ≤ w ∨ K p = 0) ∧ FinalOn (R (tag p)) (endS p) w (Vp p)) :
    FinalOn (hbind P R) s (w1 * w2) V := by
  choose w hw0 hwg hF using hR
  unfold FinalOn at hF
  choose κ instκ tag' endS' K' hF' hE' hS' hW' using hF
  let _ : ∀ p, Fintype (κ p) := instκ
  refine ⟨Σ p, κ p, inferInstance, fun x => tag' x.1 x.2, fun x => endS' x.1 x.2, fun x => K' x.1 x.2 * K x.1,
    form_bind P R s ι tag endS K hP κ tag' endS' K' hF', ?_, ?_, ?_⟩
  · rintro ⟨p, p'⟩
    exact ⟨(hE' p p').1.trans (hE p).1, (hE' p p').2.trans (hE p).2⟩
  · rintro ⟨p, p'⟩ h hh
    obtain ⟨u1, u2, hv⟩ := hS' p p' h hh
    refine ⟨u1, u2, fun v hv' => ?_⟩
    obtain ⟨c, hc⟩ := hv (K p *ᵥ v) (hV p v hv')
    exact ⟨c, by rw [← Matrix.mulVec_mulVec]; exact hc⟩
  · intro v hv
    rw [Fintype.sum_sigma]
    have step1 : ∀ p, w p * startWeight (K p *ᵥ v) ≤ ∑ p' : κ p, if (tag' p p').isSome = true ∧
        meets (endS' p p' 0) (endS' p p' 2) = true ∧ meets (endS' p p' 1) (endS' p p' 3) = true then
        startWeight ((K' p p' * K p) *ᵥ v) else 0 := fun p => by
      have := hW' p (K p *ᵥ v) (hV p v hv)
      simpa only [Matrix.mulVec_mulVec] using this
    calc w1 * w2 * startWeight v = w2 * (w1 * startWeight v) := by ring
      _ ≤ w2 * ∑ p, (if g p then startWeight (K p *ᵥ v) else 0) := mul_le_mul_of_nonneg_left (hW v hv) hw2
      _ = ∑ p, (if g p then w2 * startWeight (K p *ᵥ v) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        split_ifs <;> simp
      _ ≤ ∑ p, w p * startWeight (K p *ᵥ v) := Finset.sum_le_sum (fun p _ => by
        split_ifs with hg
        · rcases hwg p hg with h | h
          · exact mul_le_mul_of_nonneg_right h (APFOne.ChainThm.sw_nonneg _)
          · rw [h, Matrix.zero_mulVec, sw_zero_vec, mul_zero, mul_zero]
        · exact mul_nonneg (hw0 p) (APFOne.ChainThm.sw_nonneg _))
      _ ≤ _ := Finset.sum_le_sum (fun p _ => step1 p)

end Final

end APFSib.ProgThm
