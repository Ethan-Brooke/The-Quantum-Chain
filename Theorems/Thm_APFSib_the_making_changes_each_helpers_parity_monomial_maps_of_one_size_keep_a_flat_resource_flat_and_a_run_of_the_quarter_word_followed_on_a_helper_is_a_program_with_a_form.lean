/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_the_making_changes_each_helpers_parity_monomial_maps_of_one_size_keep_a_flat_resource_flat_and_a_run_of_the_quarter_word_followed_on_a_helper_is_a_program_with_a_form
title: The making changes each helper's parity; monomial maps of one size keep a flat resource flat; and a run of the
 quarter word followed on a helper is a program with a form
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 17:30 Pacific: "OK, good proceed. Let's get after it goes as far as you can."; 18:12:
 "Try harder". This seat's making (APFSib.MakeProg, rows 205 and 206: xread_next_sem, raw_transport,
 quarter_success_flat_sem), its helper programs (form_act, form_ret), its frame lemmas (unit_div_norm,
 norm_eq_of_normSq) and this pass's program lemmas (APFSib.ProgThm). The builder's quarter_parity_raw (pass 313),
 his runs (APFOne.Reach: qRun, qMap, Monomial) and his onHelper (pass 316).
status: THEOREMS, for the one world's instruments.
statement:
 1. par_ahead, par_behind, xread_flips, quarter_keeps: the x-reading changes the parity of a number's place on every
    branch, and the quarter word keeps it.
 2. only_tail, only_inner, the_making_sets_its_continuation_only_where_each_helpers_parity_is_changed.
 3. one_world_off: at every situation a branch of the quarter word takes a side to the other.
 4. kron_first_apply, kron_second_apply, flat_first, flat_second, flat_both: monomial maps of one size on the helpers
    send a multiple of a flat resource with unit phases to one.
 5. flatPhases_some, flatPhases_spec.
 6. onHelper_mul, onHelper_one, onWay4_helper, run_form: a run of the quarter word followed on a helper, then a
    program with a form where the run ends, has a form: each path follows the run and is a path of what follows after
    the run's map, or leaves it and is told `fail`; and every path of what follows is so reached.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_a_path_ending_where_a_program_never_sets_its_continuation_has_the_zero_map_a_forms_paths_have_squares_summing_to_one_and_programs_told_phases_bind_with_their_weights
import Theorems.Thm_APFSib_for_the_one_world_the_making_succeeds_with_weight_at_least_a_hundred_and_eighth_where_the_helpers_stand_at_one_place_and_context_and_tells_flat_resources
import Definitions.Def_APFOne_TheWalkOfAHelperAsAHelperProgramByAChoiceStoppedWhereAConditionHoldsThenAProgramAndTheEndToldWhetherItIsGood

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.ResWorldThm APFSib.CZResource APFSib.ResRetry
  APFSib.HelperProg APFSib.HelperProgThm APFSib.PrepProg APFSib.ProgThm APFSib.MakeProg
  APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw APFOne.Reach APFOne.Parity APFOne.WalkProg
  APFPaper6.MarkGrid APFPaper6.TurnRule3

namespace APFSib.DeliverThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

section Parity

theorem two_zmod : (1 : ZMod 2) + 1 = 0 := by decide

theorem par_ahead (k : Fin 3) (p : V3) : par (ahead k p) = par p + 1 := by
  fin_cases k <;> simp only [par, ahead] <;> push_cast <;> ring

theorem par_behind (k : Fin 3) (p : V3) : par (behind k p) = par p + 1 := by
  fin_cases k <;> simp only [par, behind] <;> push_cast <;> linear_combination (-1 : ZMod 2) * two_zmod

/-- Every branch of the one world's x-reading changes the parity of the number's place. -/
theorem xread_flips (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (x : Sit) (j : Fin (sem x 1).n) : par ((sem x 1).next j).2.2 = par x.2.2 + 1 := by
  have h := APFSib.MakeWeightThm.xread_next_sem sem h1 x j
  have h' : ((sem x 1).next j).2.2 = if j.val = 0 ∨ j.val = 1 ∨ j.val = 4 ∨ j.val = 5 then
      ahead (x.2.1 + 1) x.2.2 else behind (x.2.1 + 1) x.2.2 := congrArg Prod.snd h
  rw [h']
  split_ifs
  · exact par_ahead _ _
  · exact par_behind _ _

theorem quarter_keeps (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (x : Sit) (j : Fin (sem x 2).n) : par ((sem x 2).next j).2.2 = par x.2.2 :=
  APFOne.LiftThm.quarter_parity_raw x _ (h2 x) j

end Parity

section TheMaking

variable (sem : (s : Sit) → Fin 4 → Inst Sit)
  (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
  (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
  (meets : Sit → Sit → Bool)

include h2 in
theorem only_tail (Fa Fb : M2) (ea eb : Fin 2 → ℂ) (ok : Bool) (s4 : Fin 4 → Sit) :
    OnlyAt (tailP sem meets Fa Fb ea eb ok) s4
      (fun s' => par (s' 2).2.2 = par (s4 2).2.2 ∧ par (s' 3).2.2 = par (s4 3).2.2) := by
  unfold tailP
  refine only_meet _ _ s4 _ (fun _ r => only_act 3 (fun _ => 2) _ s4 _ (fun j5 => only_ret _ _ _ ⟨?_, ?_⟩))
    (fun _ => ⟨rfl, rfl⟩)
  · rw [Function.update_of_ne (by decide)]
  · rw [Function.update_self]
    exact quarter_keeps sem h2 (s4 3) j5

include h2 in
theorem only_inner (ea eb : Fin 2 → ℂ) (s2 : Fin 4 → Sit) :
    OnlyAt (innerP sem meets ea eb) s2
      (fun s' => par (s' 2).2.2 = par (s2 2).2.2 ∧ par (s' 3).2.2 = par (s2 3).2.2) := by
  unfold innerP
  refine only_act 2 (fun _ => 2) _ s2 _ (fun j3 => only_act 3 (fun _ => 2) _ _ _ (fun j4 =>
    only_mono _ _ _ _ (only_tail sem h2 meets _ _ ea eb _ _) (fun s' hs' => ⟨hs'.1.trans ?_, hs'.2.trans ?_⟩)))
  · rw [Function.update_of_ne (by decide), Function.update_self]
    exact quarter_keeps sem h2 (s2 2) j3
  · rw [Function.update_self, quarter_keeps sem h2, Function.update_of_ne (by decide)]

include h1 h2 in
/-- **The making changes the parity of each helper's place.** From `s`, the making sets its continuation only at ends
where each helper's place has the other parity from its place at `s`. -/
theorem the_making_sets_its_continuation_only_where_each_helpers_parity_is_changed (s : Fin 4 → Sit) :
    OnlyAt (makeP sem meets) s
      (fun s' => par (s' 2).2.2 = par (s 2).2.2 + 1 ∧ par (s' 3).2.2 = par (s 3).2.2 + 1) := by
  unfold makeP
  refine only_act 2 (fun _ => 1) _ s _ (fun j1 => only_act 3 (fun _ => 1) _ _ _ (fun j2 =>
    only_mono _ _ _ _ (only_inner sem h2 meets _ _ _) (fun s' hs' => ⟨hs'.1.trans ?_, hs'.2.trans ?_⟩)))
  · rw [Function.update_of_ne (by decide), Function.update_self]
    exact xread_flips sem h1 (s 2) j1
  · rw [Function.update_self, xread_flips sem h1, Function.update_of_ne (by decide)]

include h2 in
/-- At every situation of the one world, a branch of the quarter word takes a side to the other. -/
theorem one_world_off (x : Sit) :
    ∃ (a : Fin 4) (j : Fin (sem x a).n), (sem x a).K j 0 1 ≠ 0 ∨ (sem x a).K j 1 0 ≠ 0 := by
  obtain ⟨e, -⟩ := APFSib.MakeWeightThm.raw_transport (sem x 2) _ (h2 x)
  have hn : 0 < (sem x 2).n := by
    rw [e]
    show 0 < 32
    norm_num
  obtain ⟨hall, h00, -⟩ := APFSib.MakeProgThm.quarter_success_flat_sem sem h2 x ⟨0, hn⟩ (by show 0 < 16; norm_num)
  refine ⟨2, ⟨0, hn⟩, Or.inl (fun h => h00 ?_)⟩
  have := hall 0 1
  rw [h, norm_zero] at this
  exact norm_eq_zero.mp this.symm

end TheMaking

section Flat

theorem kron_first_apply (M : M2) (f : Fin 2 × Fin 2 → ℂ) (a b : Fin 2) :
    (APFTarget.kron M (1 : M2) *ᵥ f) (a, b) = M a 0 * f (0, b) + M a 1 * f (1, b) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, APFTarget.kron, Matrix.one_apply]
  fin_cases b <;> simp

theorem kron_second_apply (M : M2) (f : Fin 2 × Fin 2 → ℂ) (a b : Fin 2) :
    (APFTarget.kron (1 : M2) M *ᵥ f) (a, b) = M b 0 * f (a, 0) + M b 1 * f (a, 1) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, APFTarget.kron, Matrix.one_apply]
  fin_cases a <;> simp

/-- A monomial map of one size on the first helper sends a flat resource with unit phases to a multiple of one. -/
theorem flat_first (M : M2) (hne : Monomial M)
    (hM : (M 0 1 = 0 ∧ M 1 0 = 0 ∧ Complex.normSq (M 0 0) = Complex.normSq (M 1 1)) ∨
      (M 0 0 = 0 ∧ M 1 1 = 0 ∧ Complex.normSq (M 0 1) = Complex.normSq (M 1 0)))
    (u1 u2 : Fin 2 → ℂ) (h1 : ∀ x, ‖u1 x‖ = 1) (h2 : ∀ y, ‖u2 y‖ = 1) :
    ∃ (g1 g2 : Fin 2 → ℂ) (c : ℂ), (∀ x, ‖g1 x‖ = 1) ∧ (∀ y, ‖g2 y‖ = 1) ∧
      APFTarget.kron M (1 : M2) *ᵥ flatRes u1 u2 = c • flatRes g1 g2 := by
  rcases hM with ⟨h01, h10, hsz⟩ | ⟨h00, h11, hsz⟩
  · have hn0 : M 0 0 ≠ 0 := by
      rcases hne with h | h
      · exact h.2.2.1
      · exact absurd h01 h.2.2.1
    have hn1 : M 1 1 ≠ 0 := by
      rcases hne with h | h
      · exact h.2.2.2
      · exact absurd h01 h.2.2.1
    have hμ : ((‖M 0 0‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn0)
    have hnn : ‖M 0 0‖ = ‖M 1 1‖ := APFSib.FrameThm.norm_eq_of_normSq _ _ hsz
    refine ⟨![M 0 0 / ((‖M 0 0‖ : ℝ) : ℂ) * u1 0, M 1 1 / ((‖M 0 0‖ : ℝ) : ℂ) * u1 1], u2, ((‖M 0 0‖ : ℝ) : ℂ), ?_, h2, ?_⟩
    · intro x
      fin_cases x
      · show ‖M 0 0 / ((‖M 0 0‖ : ℝ) : ℂ) * u1 0‖ = 1
        rw [norm_mul, APFSib.FrameThm.unit_div_norm _ hn0, h1, mul_one]
      · show ‖M 1 1 / ((‖M 0 0‖ : ℝ) : ℂ) * u1 1‖ = 1
        rw [hnn, norm_mul, APFSib.FrameThm.unit_div_norm _ hn1, h1, mul_one]
    · ext ⟨a, b⟩
      rw [kron_first_apply]
      fin_cases a
      · simp only [flatRes, Pi.smul_apply, smul_eq_mul, h01, zero_mul, add_zero, Fin.zero_eta, Matrix.cons_val_zero]
        field_simp
      · simp only [flatRes, Pi.smul_apply, smul_eq_mul, h10, zero_mul, zero_add, Fin.mk_one, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        field_simp
  · have hn0 : M 0 1 ≠ 0 := by
      rcases hne with h | h
      · exact absurd h00 h.2.2.1
      · exact h.2.2.1
    have hn1 : M 1 0 ≠ 0 := by
      rcases hne with h | h
      · exact absurd h00 h.2.2.1
      · exact h.2.2.2
    have hμ : ((‖M 0 1‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn0)
    have hnn : ‖M 0 1‖ = ‖M 1 0‖ := APFSib.FrameThm.norm_eq_of_normSq _ _ hsz
    refine ⟨![M 0 1 / ((‖M 0 1‖ : ℝ) : ℂ) * u1 1, M 1 0 / ((‖M 0 1‖ : ℝ) : ℂ) * u1 0], ![u2 0, -u2 1],
      ((‖M 0 1‖ : ℝ) : ℂ), ?_, ?_, ?_⟩
    · intro x
      fin_cases x
      · show ‖M 0 1 / ((‖M 0 1‖ : ℝ) : ℂ) * u1 1‖ = 1
        rw [norm_mul, APFSib.FrameThm.unit_div_norm _ hn0, h1, mul_one]
      · show ‖M 1 0 / ((‖M 0 1‖ : ℝ) : ℂ) * u1 0‖ = 1
        rw [hnn, norm_mul, APFSib.FrameThm.unit_div_norm _ hn1, h1, mul_one]
    · intro y
      fin_cases y
      · exact h2 0
      · show ‖-u2 1‖ = 1
        rw [norm_neg, h2]
    · ext ⟨a, b⟩
      rw [kron_first_apply]
      fin_cases a <;> fin_cases b <;>
        simp [flatRes, h00, h11] <;> field_simp

/-- A monomial map of one size on the second helper sends a flat resource with unit phases to a multiple of one. -/
theorem flat_second (M : M2) (hne : Monomial M)
    (hM : (M 0 1 = 0 ∧ M 1 0 = 0 ∧ Complex.normSq (M 0 0) = Complex.normSq (M 1 1)) ∨
      (M 0 0 = 0 ∧ M 1 1 = 0 ∧ Complex.normSq (M 0 1) = Complex.normSq (M 1 0)))
    (u1 u2 : Fin 2 → ℂ) (h1 : ∀ x, ‖u1 x‖ = 1) (h2 : ∀ y, ‖u2 y‖ = 1) :
    ∃ (g1 g2 : Fin 2 → ℂ) (c : ℂ), (∀ x, ‖g1 x‖ = 1) ∧ (∀ y, ‖g2 y‖ = 1) ∧
      APFTarget.kron (1 : M2) M *ᵥ flatRes u1 u2 = c • flatRes g1 g2 := by
  rcases hM with ⟨h01, h10, hsz⟩ | ⟨h00, h11, hsz⟩
  · have hn0 : M 0 0 ≠ 0 := by
      rcases hne with h | h
      · exact h.2.2.1
      · exact absurd h01 h.2.2.1
    have hn1 : M 1 1 ≠ 0 := by
      rcases hne with h | h
      · exact h.2.2.2
      · exact absurd h01 h.2.2.1
    have hμ : ((‖M 0 0‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn0)
    have hnn : ‖M 0 0‖ = ‖M 1 1‖ := APFSib.FrameThm.norm_eq_of_normSq _ _ hsz
    refine ⟨u1, ![M 0 0 / ((‖M 0 0‖ : ℝ) : ℂ) * u2 0, M 1 1 / ((‖M 0 0‖ : ℝ) : ℂ) * u2 1], ((‖M 0 0‖ : ℝ) : ℂ), h1, ?_, ?_⟩
    · intro y
      fin_cases y
      · show ‖M 0 0 / ((‖M 0 0‖ : ℝ) : ℂ) * u2 0‖ = 1
        rw [norm_mul, APFSib.FrameThm.unit_div_norm _ hn0, h2, mul_one]
      · show ‖M 1 1 / ((‖M 0 0‖ : ℝ) : ℂ) * u2 1‖ = 1
        rw [hnn, norm_mul, APFSib.FrameThm.unit_div_norm _ hn1, h2, mul_one]
    · ext ⟨a, b⟩
      rw [kron_second_apply]
      fin_cases a <;> fin_cases b <;>
        simp [flatRes, h01, h10] <;> field_simp
  · have hn0 : M 0 1 ≠ 0 := by
      rcases hne with h | h
      · exact absurd h00 h.2.2.1
      · exact h.2.2.1
    have hn1 : M 1 0 ≠ 0 := by
      rcases hne with h | h
      · exact absurd h00 h.2.2.1
      · exact h.2.2.2
    have hμ : ((‖M 0 1‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn0)
    have hnn : ‖M 0 1‖ = ‖M 1 0‖ := APFSib.FrameThm.norm_eq_of_normSq _ _ hsz
    refine ⟨![u1 0, -u1 1], ![M 0 1 / ((‖M 0 1‖ : ℝ) : ℂ) * u2 1, M 1 0 / ((‖M 0 1‖ : ℝ) : ℂ) * u2 0],
      ((‖M 0 1‖ : ℝ) : ℂ), ?_, ?_, ?_⟩
    · intro x
      fin_cases x
      · exact h1 0
      · show ‖-u1 1‖ = 1
        rw [norm_neg, h1]
    · intro y
      fin_cases y
      · show ‖M 0 1 / ((‖M 0 1‖ : ℝ) : ℂ) * u2 1‖ = 1
        rw [norm_mul, APFSib.FrameThm.unit_div_norm _ hn0, h2, mul_one]
      · show ‖M 1 0 / ((‖M 0 1‖ : ℝ) : ℂ) * u2 0‖ = 1
        rw [hnn, norm_mul, APFSib.FrameThm.unit_div_norm _ hn1, h2, mul_one]
    · ext ⟨a, b⟩
      rw [kron_second_apply]
      fin_cases a <;> fin_cases b <;>
        simp [flatRes, h00, h11] <;> field_simp

/-- Monomial maps of one size on both helpers send a multiple of a flat resource with unit phases to one. -/
theorem flat_both (Ma Mb : M2) (hnea : Monomial Ma) (hneb : Monomial Mb)
    (hMa : (Ma 0 1 = 0 ∧ Ma 1 0 = 0 ∧ Complex.normSq (Ma 0 0) = Complex.normSq (Ma 1 1)) ∨
      (Ma 0 0 = 0 ∧ Ma 1 1 = 0 ∧ Complex.normSq (Ma 0 1) = Complex.normSq (Ma 1 0)))
    (hMb : (Mb 0 1 = 0 ∧ Mb 1 0 = 0 ∧ Complex.normSq (Mb 0 0) = Complex.normSq (Mb 1 1)) ∨
      (Mb 0 0 = 0 ∧ Mb 1 1 = 0 ∧ Complex.normSq (Mb 0 1) = Complex.normSq (Mb 1 0)))
    (u1 u2 : Fin 2 → ℂ) (h1 : ∀ x, ‖u1 x‖ = 1) (h2 : ∀ y, ‖u2 y‖ = 1) (c : ℂ) :
    ∃ u : (Fin 2 → ℂ) × (Fin 2 → ℂ), (∀ x, ‖u.1 x‖ = 1) ∧ (∀ y, ‖u.2 y‖ = 1) ∧
      ∃ c' : ℂ, APFTarget.kron Ma Mb *ᵥ (c • flatRes u1 u2) = c' • flatRes u.1 u.2 := by
  obtain ⟨g1, g2, cb, hg1, hg2, eb⟩ := flat_second Mb hneb hMb u1 u2 h1 h2
  obtain ⟨f1, f2, ca, hf1, hf2, ea⟩ := flat_first Ma hnea hMa g1 g2 hg1 hg2
  refine ⟨(f1, f2), hf1, hf2, c * cb * ca, ?_⟩
  have hk : APFTarget.kron Ma Mb = APFTarget.kron Ma (1 : M2) * APFTarget.kron (1 : M2) Mb := by
    rw [kron_mulG, Matrix.mul_one, Matrix.one_mul]
  rw [hk, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, eb, Matrix.mulVec_smul, ea, smul_smul, smul_smul]

theorem flatPhases_some (φ : Fin 2 × Fin 2 → ℂ)
    (h : ∃ u : (Fin 2 → ℂ) × (Fin 2 → ℂ), (∀ x, ‖u.1 x‖ = 1) ∧ (∀ y, ‖u.2 y‖ = 1) ∧
      ∃ c : ℂ, φ = c • flatRes u.1 u.2) : (flatPhases φ).isSome = true := by
  unfold flatPhases
  rw [dif_pos h]
  rfl

theorem flatPhases_spec (φ : Fin 2 × Fin 2 → ℂ) (g : (Fin 2 → ℂ) × (Fin 2 → ℂ)) (h : flatPhases φ = some g) :
    (∀ x, ‖g.1 x‖ = 1) ∧ (∀ y, ‖g.2 y‖ = 1) ∧ ∃ c : ℂ, φ = c • flatRes g.1 g.2 := by
  unfold flatPhases at h
  by_cases hex : ∃ u : (Fin 2 → ℂ) × (Fin 2 → ℂ), (∀ x, ‖u.1 x‖ = 1) ∧ (∀ y, ‖u.2 y‖ = 1) ∧
      ∃ c : ℂ, φ = c • flatRes u.1 u.2
  · rw [dif_pos hex] at h
    rw [← Option.some.inj h]
    exact Classical.choose_spec hex
  · rw [dif_neg hex] at h
    exact absurd h (by simp)

end Flat

section Runs

theorem onHelper_mul (i : Fin 4) (X Y : M2) : onHelper i X * onHelper i Y = onHelper i (X * Y) := by
  unfold onHelper
  split_ifs <;> rw [kron_mulG] <;> simp

theorem kron_one_one2 : APFTarget.kron (1 : M2) (1 : M2) = (1 : M4) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [APFTarget.kron, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem onHelper_one (i : Fin 4) : onHelper i (1 : M2) = 1 := by
  unfold onHelper
  split_ifs <;> exact kron_one_one2

theorem onWay4_helper (i : Fin 4) (hi : i = 2 ∨ i = 3) (X : M2) :
    onWay4 i X = APFTarget.kron (1 : M4) (onHelper i X) := by
  rcases hi with rfl | rfl
  · rw [onWay4_two]
    simp [onHelper]
  · rw [onWay4_three]
    simp [onHelper]

/-- **A run of the quarter word followed on a helper, as a program.** If what follows has a form where the run ends,
the run then that has a form from `s`: each path either follows the run, and is a path of what follows after the run's
map on that helper, or leaves it, told `fail`, with the other numbers where they were; and every path of what follows
is so reached. -/
theorem run_form (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (meets : Sit → Sit → Bool) {T : Type} (i : Fin 4) (hi : i = 2 ∨ i = 3) (fail : T) (D : HProg sem meets T) :
    ∀ (js : List (Fin 32)) (s : Fin 4 → Sit) (ιD : Type) [Fintype ιD] (tagD : ιD → T) (endD : ιD → Fin 4 → Sit)
      (KD : ιD → M4), PFormAt D (Function.update s i (qRun (s i) js)) ιD tagD endD KD →
      ∃ (ι : Type) (_ : Fintype ι) (tag : ι → T) (endS : ι → Fin 4 → Sit) (K : ι → M4),
        PFormAt (runP sem meets i fail D js) s ι tag endS K ∧
        (∀ p, (∃ pD, tag p = tagD pD ∧ endS p = endD pD ∧ K p = KD pD * onHelper i (qMap (s i) js)) ∨
          (tag p = fail ∧ ∀ k, k ≠ i → endS p k = s k)) ∧
        (∀ pD, ∃ p, tag p = tagD pD ∧ endS p = endD pD ∧ K p = KD pD * onHelper i (qMap (s i) js)) := by
  intro js
  induction js with
  | nil =>
    intro s ιD _ tagD endD KD hD
    have e : Function.update s i (qRun (s i) []) = s := Function.update_eq_self i s
    rw [e] at hD
    refine ⟨ιD, inferInstance, tagD, endD, KD, hD, fun p => Or.inl ⟨p, rfl, rfl, ?_⟩, fun pD => ⟨pD, rfl, rfl, ?_⟩⟩
    · show KD p = KD p * onHelper i (1 : M2)
      rw [onHelper_one, Matrix.mul_one]
    · show KD pD = KD pD * onHelper i (1 : M2)
      rw [onHelper_one, Matrix.mul_one]
  | cons j js ih =>
    intro s ιD _ tagD endD KD hD
    obtain ⟨e, ht⟩ := APFSib.MakeWeightThm.raw_transport (sem (s i) 2) _ (h2 (s i))
    have hbr : ∀ j' : Fin (sem (s i) 2).n, ∃ (ι' : Type) (_ : Fintype ι') (tag' : ι' → T)
        (endS' : ι' → Fin 4 → Sit) (K' : ι' → M4),
        PFormAt (if j'.val = j.val then runP sem meets i fail D js else hret fail)
          (Function.update s i ((sem (s i) 2).next j')) ι' tag' endS' K' ∧
        (∀ p', (j'.val = j.val ∧ ∃ pD, tag' p' = tagD pD ∧ endS' p' = endD pD ∧
            K' p' = KD pD * onHelper i (qMap (quarterNext (s i) j) js)) ∨
          (tag' p' = fail ∧ ∀ k, k ≠ i → endS' p' k = s k)) ∧
        (j'.val = j.val → ∀ pD, ∃ p', tag' p' = tagD pD ∧ endS' p' = endD pD ∧
          K' p' = KD pD * onHelper i (qMap (quarterNext (s i) j) js)) := by
      intro j'
      by_cases hj : j'.val = j.val
      · have hnext : (sem (s i) 2).next j' = quarterNext (s i) j := by
          rw [(ht j').2]
          show quarterNext (s i) (Fin.cast e j') = quarterNext (s i) j
          congr 1
          exact Fin.ext hj
        have hD' : PFormAt D (Function.update (Function.update s i ((sem (s i) 2).next j')) i
            (qRun ((Function.update s i ((sem (s i) 2).next j')) i) js)) ιD tagD endD KD := by
          rw [Function.update_self, Function.update_idem, hnext]
          exact hD
        obtain ⟨ι', inst', tag', endS', K', hF, hA, hB⟩ :=
          ih (Function.update s i ((sem (s i) 2).next j')) ιD tagD endD KD hD'
        refine ⟨ι', inst', tag', endS', K', by rw [if_pos hj]; exact hF, fun p' => ?_, fun _ pD => ?_⟩
        · rcases hA p' with ⟨pD, e1, e2, e3⟩ | ⟨e1, e2⟩
          · refine Or.inl ⟨hj, pD, e1, e2, ?_⟩
            rw [e3, Function.update_self, hnext]
          · exact Or.inr ⟨e1, fun k hk => by rw [e2 k hk, Function.update_of_ne hk]⟩
        · obtain ⟨p', e1, e2, e3⟩ := hB pD
          exact ⟨p', e1, e2, by rw [e3, Function.update_self, hnext]⟩
      · exact ⟨Unit, inferInstance, fun _ => fail, fun _ => Function.update s i ((sem (s i) 2).next j'), fun _ => 1,
          by rw [if_neg hj]; exact form_ret fail _,
          fun _ => Or.inr ⟨rfl, fun k hk => Function.update_of_ne hk _ _⟩, fun h => absurd h hj⟩
    choose ι' inst' tag' endS' K' hF hA hB using hbr
    let _ : ∀ j', Fintype (ι' j') := inst'
    have hform := form_act (A := fun _ => Fin 4) (sem := sem) (meets := meets) i (fun _ => (2 : Fin 4))
      (fun _ j' => if j'.val = j.val then runP sem meets i fail D js else hret fail) s
      (fun j' => onHelper i ((sem (s i) 2).K j')) (fun j' => onWay4_helper i hi _) ι' tag' endS' K' hF
    refine ⟨Σ j', ι' j', inferInstance, _, _, _, hform, ?_, ?_⟩
    · rintro ⟨j', p'⟩
      rcases hA j' p' with ⟨hj, pD, e1, e2, e3⟩ | h
      · refine Or.inl ⟨pD, e1, e2, ?_⟩
        show K' j' p' * onHelper i ((sem (s i) 2).K j') = KD pD * onHelper i (qMap (s i) (j :: js))
        rw [e3, Matrix.mul_assoc, onHelper_mul, (ht j').1]
        have hc : Fin.cast e j' = j := Fin.ext hj
        rw [hc]
        rfl
      · exact Or.inr h
    · intro pD
      obtain ⟨p', e1, e2, e3⟩ := hB (Fin.cast e.symm j) rfl pD
      refine ⟨⟨Fin.cast e.symm j, p'⟩, e1, e2, ?_⟩
      show K' (Fin.cast e.symm j) p' * onHelper i ((sem (s i) 2).K (Fin.cast e.symm j)) =
        KD pD * onHelper i (qMap (s i) (j :: js))
      rw [e3, Matrix.mul_assoc, onHelper_mul, (ht _).1]
      rfl

end Runs

end APFSib.DeliverThm
