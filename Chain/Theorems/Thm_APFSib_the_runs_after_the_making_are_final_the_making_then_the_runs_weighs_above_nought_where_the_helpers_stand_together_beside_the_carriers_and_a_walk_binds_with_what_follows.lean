/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_the_runs_after_the_making_are_final_the_making_then_the_runs_weighs_above_nought_where_the_helpers_stand_together_beside_the_carriers_and_a_walk_binds_with_what_follows
title: The runs after the making are final; the making then the runs weighs above nought where the helpers stand
 together beside the carriers; and a walk binds with what follows
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 17:30 Pacific: "OK, good proceed. Let's get after it goes as far as you can."; 18:12:
 "Try harder". This seat's making and its weight (rows 205 and 206), its meeting rule of one place and one context,
 and this pass's program lemmas (APFSib.ProgThm) and one-world lemmas (APFSib.DeliverThm). The builder's runs
 (APFOne.Reach) and sw_nonneg.
status: THEOREMS, for the one world's instruments and the meeting rule of one place and one context.
statement:
 1. pos_lower_bound, vecMulVec_mulVec', kron_scaled2, onHelper_two, onHelper_three, par_beside, final_mono,
    final_congr: small steps.
 2. deliver_final: from s, the run ra on the first helper then rb on the second, the end told the phases the
    resource then has, is final on the multiples of the resource: with weight w where the runs' maps together have
    square w, the phases are there and each carrier ends meeting its helper; and with weight nought always.
 3. deliver_level: with runs that reach each carrier's place and context where the parities agree, by monomial maps
    of one size, the weight is above nought where each helper's place has its carrier's parity.
 4. make_level: the making, then the runs where it tells a resource, is final from every s; and where the helpers
    stand at one place and context, of the other parity from each carrier's place, its weight is above nought. The
    paths of the making that end at the wrong parity have the zero map.
 5. walk_level: a walk whose good paths weigh at least η, then a final program where it is told good, is final with
    weight η m, where m is a lower bound of what follows after the good paths.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_making_changes_each_helpers_parity_monomial_maps_of_one_size_keep_a_flat_resource_flat_and_a_run_of_the_quarter_word_followed_on_a_helper_is_a_program_with_a_form

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.ResWorldThm APFSib.CZResource APFSib.ResRetry
  APFSib.HelperProg APFSib.HelperProgThm APFSib.PrepProg APFSib.ProgThm APFSib.MakeProg APFSib.DeliverThm
  APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw APFOne.Reach APFOne.Parity APFOne.WalkProg
  APFPaper6.MarkGrid APFPaper6.TurnRule3

namespace APFSib.PrepThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Ph" => Option ((Fin 2 → ℂ) × (Fin 2 → ℂ))

section Small

theorem pos_lower_bound {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ p, 0 < f p) : ∃ m : ℝ, 0 < m ∧ ∀ p, m ≤ f p := by
  by_cases hne : Nonempty ι
  · obtain ⟨p0, -, hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    exact ⟨f p0, hf p0, fun p => hmin p (Finset.mem_univ p)⟩
  · exact ⟨1, one_pos, fun p => absurd ⟨p⟩ hne⟩

theorem vecMulVec_mulVec' (ψ ρ v : Fin 2 × Fin 2 → ℂ) : Matrix.vecMulVec ψ ρ *ᵥ v = (ρ ⬝ᵥ v) • ψ := by
  ext x
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun y _ => by ring)

theorem kron_scaled2 (X Y : M2) (rx ry : ℝ) (hX : Xᴴ * X = (rx : ℂ) • 1) (hY : Yᴴ * Y = (ry : ℂ) • 1) :
    (APFTarget.kron X Y)ᴴ * APFTarget.kron X Y = ((rx * ry : ℝ) : ℂ) • 1 := by
  rw [APFSib.MakeWeightThm.kron_conjTranspose, kron_mulG, hX, hY]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [APFTarget.kron, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq, Complex.ofReal_mul]
  split_ifs <;> simp_all

theorem onHelper_two (X : M2) : onHelper 2 X = APFTarget.kron X (1 : M2) := by
  unfold onHelper
  rw [if_pos rfl]

theorem onHelper_three (X : M2) : onHelper 3 X = APFTarget.kron (1 : M2) X := by
  unfold onHelper
  rw [if_neg (by decide)]

theorem par_beside (c : Sit) : par (beside c).2 + 1 = par c.2.2 := by
  have h : par (beside c).2 = par c.2.2 + 1 := by
    show par (APFOne.TubeForm.vadd c.2.2 ⟨1, 0, 0⟩) = par c.2.2 + 1
    rw [APFOne.ParityThm.par_vadd]
    congr 1
  rw [h, add_assoc, two_zmod, add_zero]

end Small

section Levels

variable (sem : (s : Sit) → Fin 4 → Inst Sit)
  (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
  (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)

omit sem in
theorem final_mono {meets : Sit → Sit → Bool} {sem : (s : Sit) → Fin 4 → Inst Sit} (P : HProg sem meets Ph)
    (s : Fin 4 → Sit) (w w' : ℝ) (V : (Fin 2 × Fin 2 → ℂ) → Prop) (h : FinalOn P s w V) (hw : w' ≤ w) :
    FinalOn P s w' V := by
  obtain ⟨ι, inst, tag, endS, K, hF, hE, hS, hW⟩ := h
  exact ⟨ι, inst, tag, endS, K, hF, hE, hS, fun v hv =>
    le_trans (mul_le_mul_of_nonneg_right hw (APFOne.ChainThm.sw_nonneg v)) (hW v hv)⟩

omit sem in
theorem final_congr {meets : Sit → Sit → Bool} {sem : (s : Sit) → Fin 4 → Inst Sit} (P Q : HProg sem meets Ph)
    (s : Fin 4 → Sit) (w : ℝ) (V : (Fin 2 × Fin 2 → ℂ) → Prop) (h : ∀ k, P k s = Q k s) (hQ : FinalOn Q s w V) :
    FinalOn P s w V := by
  obtain ⟨ι, inst, tag, endS, K, hF, hE, hS, hW⟩ := hQ
  exact ⟨ι, inst, tag, endS, K, form_congr P Q s h ι tag endS K hF, hE, hS, hW⟩

include h2 in
/-- **The runs after the making.** From `s`, the run `ra` on the first helper then `rb` on the second, the end told
the phases the resource `ψ` then has, is final on the multiples of `ψ`: with weight w where the runs' maps together
have square w, the phases are there, and the runs end with each carrier meeting its helper; and with weight nought
always. -/
theorem deliver_final (ra rb : (Fin 4 → Sit) → List (Fin 32)) (ψ : Fin 2 × Fin 2 → ℂ) (s : Fin 4 → Sit)
    (V : (Fin 2 × Fin 2 → ℂ) → Prop) (hV : ∀ v, V v → ∃ c0 : ℂ, v = c0 • ψ) (w : ℝ)
    (hw : w = 0 ∨ ((flatPhases (APFTarget.kron (qMap (s 2) (ra s)) (qMap (s 3) (rb s)) *ᵥ ψ)).isSome = true ∧
      oneWorldMeets (s 0) (qRun (s 2) (ra s)) = true ∧ oneWorldMeets (s 1) (qRun (s 3) (rb s)) = true ∧
      (APFTarget.kron (qMap (s 2) (ra s)) (qMap (s 3) (rb s)))ᴴ * APFTarget.kron (qMap (s 2) (ra s)) (qMap (s 3) (rb s)) =
        (w : ℂ) • 1)) :
    FinalOn (deliverP sem ra rb ψ) s w V := by
  have e3 : (Function.update s 2 (qRun (s 2) (ra s))) 3 = s 3 := Function.update_of_ne (by decide) _ _
  obtain ⟨ιB, instB, tagB, endB, KB, hFB, hAB, hBB⟩ := run_form sem h2 oneWorldMeets 3 (Or.inr rfl) none
    (hret (flatPhases (APFTarget.kron (qMap (s 2) (ra s)) (qMap (s 3) (rb s)) *ᵥ ψ))) (rb s)
    (Function.update s 2 (qRun (s 2) (ra s))) Unit _ _ _ (form_ret _ _)
  obtain ⟨ιA, instA, tagA, endA, KA, hFA, hAA, hBA⟩ := run_form sem h2 oneWorldMeets 2 (Or.inl rfl) none
    (runP sem oneWorldMeets 3 none
      (hret (flatPhases (APFTarget.kron (qMap (s 2) (ra s)) (qMap (s 3) (rb s)) *ᵥ ψ))) (rb s)) (ra s) s ιB tagB endB KB hFB
  have hkk : (1 : M4) * onHelper 3 (qMap (s 3) (rb s)) * onHelper 2 (qMap (s 2) (ra s)) =
      APFTarget.kron (qMap (s 2) (ra s)) (qMap (s 3) (rb s)) := by
    rw [Matrix.one_mul, onHelper_three, onHelper_two, kron_mulG, Matrix.one_mul, Matrix.mul_one]
  have hdes : ∀ p h, tagA p = some h →
      flatPhases (APFTarget.kron (qMap (s 2) (ra s)) (qMap (s 3) (rb s)) *ᵥ ψ) = some h ∧
        KA p = APFTarget.kron (qMap (s 2) (ra s)) (qMap (s 3) (rb s)) := by
    intro p h hh
    rcases hAA p with ⟨pB, e1, -, e3'⟩ | ⟨e1, -⟩
    · rcases hAB pB with ⟨-, f1, -, f3⟩ | ⟨f1, -⟩
      · refine ⟨by rw [← f1, ← e1]; exact hh, ?_⟩
        rw [e3', f3, e3]
        exact hkk
      · rw [e1, f1] at hh
        exact absurd hh (by simp)
    · rw [e1] at hh
      exact absurd hh (by simp)
  refine ⟨ιA, instA, tagA, endA, KA, form_congr _ _ s (fun _ => rfl) ιA tagA endA KA hFA, ?_, ?_, ?_⟩
  · intro p
    rcases hAA p with ⟨pB, -, e2, -⟩ | ⟨-, e2⟩
    · rw [e2]
      rcases hAB pB with ⟨-, -, f2, -⟩ | ⟨-, f2⟩
      · rw [f2]
        exact ⟨by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)],
          by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]⟩
      · exact ⟨(f2 0 (by decide)).trans (Function.update_of_ne (by decide) _ _),
          (f2 1 (by decide)).trans (Function.update_of_ne (by decide) _ _)⟩
    · exact ⟨e2 0 (by decide), e2 1 (by decide)⟩
  · intro p h hh
    obtain ⟨hph, hK⟩ := hdes p h hh
    obtain ⟨hu1, hu2, c, hc⟩ := flatPhases_spec _ h hph
    refine ⟨hu1, hu2, fun v hv => ?_⟩
    obtain ⟨c0, rfl⟩ := hV v hv
    exact ⟨c0 * c, by rw [hK, Matrix.mulVec_smul, hc, smul_smul]⟩
  · intro v _
    rcases hw with rfl | ⟨hs, hma, hmb, hr⟩
    · rw [zero_mul]
      exact Finset.sum_nonneg (fun p _ => by
        split_ifs
        · exact APFOne.ChainThm.sw_nonneg _
        · exact le_refl 0)
    · obtain ⟨pB, g1, g2, g3⟩ := hBB ()
      obtain ⟨p0, f1, f2, f3⟩ := hBA pB
      have hK0 : KA p0 = APFTarget.kron (qMap (s 2) (ra s)) (qMap (s 3) (rb s)) := by
        rw [f3, g3, e3]
        exact hkk
      have hend : endA p0 = Function.update (Function.update s 2 (qRun (s 2) (ra s))) 3 (qRun (s 3) (rb s)) := by
        rw [f2, g2, e3]
      have hcond : (tagA p0).isSome = true ∧ oneWorldMeets (endA p0 0) (endA p0 2) = true ∧
          oneWorldMeets (endA p0 1) (endA p0 3) = true := by
        refine ⟨by rw [f1, g1]; exact hs, ?_, ?_⟩
        · rw [hend, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), Function.update_self]
          exact hma
        · rw [hend, Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self]
          exact hmb
      calc w * startWeight v = startWeight (KA p0 *ᵥ v) := by
            rw [hK0, APFSib.MakeWeightThm.sw_scaled _ w hr]
        _ = (if (tagA p0).isSome = true ∧ oneWorldMeets (endA p0 0) (endA p0 2) = true ∧
              oneWorldMeets (endA p0 1) (endA p0 3) = true then startWeight (KA p0 *ᵥ v) else 0) := by
            rw [if_pos hcond]
        _ ≤ _ := Finset.single_le_sum (f := fun p => if (tagA p).isSome = true ∧
              oneWorldMeets (endA p 0) (endA p 2) = true ∧ oneWorldMeets (endA p 1) (endA p 3) = true then
              startWeight (KA p *ᵥ v) else 0) (fun p _ => by
            show (0 : ℝ) ≤ if _ then _ else _
            split_ifs
            · exact APFOne.ChainThm.sw_nonneg _
            · exact le_refl 0) (Finset.mem_univ p0)

include h2 in
theorem deliver_level (run : Sit → Sit → List (Fin 32))
    (hrun : ∀ x y : Sit, par y.2.2 = par x.2.2 → (qRun x (run x y)).2.2 = y.2.2 ∧ (qRun x (run x y)).2.1 = y.2.1 ∧
      Monomial (qMap x (run x y)) ∧
      (∃ r : ℝ, 0 < r ∧ (qMap x (run x y))ᴴ * qMap x (run x y) = (r : ℂ) • (1 : M2)) ∧
      ((qMap x (run x y) 0 1 = 0 ∧ qMap x (run x y) 1 0 = 0 ∧
          Complex.normSq (qMap x (run x y) 0 0) = Complex.normSq (qMap x (run x y) 1 1)) ∨
        (qMap x (run x y) 0 0 = 0 ∧ qMap x (run x y) 1 1 = 0 ∧
          Complex.normSq (qMap x (run x y) 0 1) = Complex.normSq (qMap x (run x y) 1 0))))
    (ψ : Fin 2 × Fin 2 → ℂ) (u1 u2 : Fin 2 → ℂ) (hu1 : ∀ x, ‖u1 x‖ = 1) (hu2 : ∀ y, ‖u2 y‖ = 1) (cψ : ℂ)
    (hψ : ψ = cψ • flatRes u1 u2) (s : Fin 4 → Sit) (V : (Fin 2 × Fin 2 → ℂ) → Prop)
    (hV : ∀ v, V v → ∃ c0 : ℂ, v = c0 • ψ) :
    ∃ w : ℝ, 0 ≤ w ∧
      FinalOn (deliverP sem (fun s' => run (s' 2) (s' 0)) (fun s' => run (s' 3) (s' 1)) ψ) s w V ∧
      (par (s 0).2.2 = par (s 2).2.2 → par (s 1).2.2 = par (s 3).2.2 → 0 < w) := by
  by_cases hp : par (s 0).2.2 = par (s 2).2.2 ∧ par (s 1).2.2 = par (s 3).2.2
  · obtain ⟨ha1, ha2, hma, ⟨ra, hra0, hra⟩, hda⟩ := hrun (s 2) (s 0) hp.1
    obtain ⟨hb1, hb2, hmb, ⟨rb, hrb0, hrb⟩, hdb⟩ := hrun (s 3) (s 1) hp.2
    refine ⟨ra * rb, le_of_lt (mul_pos hra0 hrb0),
      deliver_final sem h2 _ _ ψ s V hV (ra * rb) (Or.inr ⟨?_, ?_, ?_, ?_⟩), fun _ _ => mul_pos hra0 hrb0⟩
    · refine flatPhases_some _ ?_
      rw [hψ]
      exact flat_both _ _ hma hmb hda hdb u1 u2 hu1 hu2 cψ
    · exact APFSib.MakeWeightThm.meets_of_snd _ _ (Prod.ext ha2.symm ha1.symm)
    · exact APFSib.MakeWeightThm.meets_of_snd _ _ (Prod.ext hb2.symm hb1.symm)
    · exact kron_scaled2 _ _ ra rb hra hrb
  · exact ⟨0, le_refl 0, deliver_final sem h2 _ _ ψ s V hV 0 (Or.inl rfl), fun ha hb => absurd ⟨ha, hb⟩ hp⟩

include h1 h2 in
/-- **The making, then the runs.** From every `s` the making then the runs is final; and where the helpers stand
together, at a place of the other parity from each carrier's, with weight above nought. -/
theorem make_level (run : Sit → Sit → List (Fin 32))
    (hrun : ∀ x y : Sit, par y.2.2 = par x.2.2 → (qRun x (run x y)).2.2 = y.2.2 ∧ (qRun x (run x y)).2.1 = y.2.1 ∧
      Monomial (qMap x (run x y)) ∧
      (∃ r : ℝ, 0 < r ∧ (qMap x (run x y))ᴴ * qMap x (run x y) = (r : ℂ) • (1 : M2)) ∧
      ((qMap x (run x y) 0 1 = 0 ∧ qMap x (run x y) 1 0 = 0 ∧
          Complex.normSq (qMap x (run x y) 0 0) = Complex.normSq (qMap x (run x y) 1 1)) ∨
        (qMap x (run x y) 0 0 = 0 ∧ qMap x (run x y) 1 1 = 0 ∧
          Complex.normSq (qMap x (run x y) 0 1) = Complex.normSq (qMap x (run x y) 1 0))))
    (s : Fin 4 → Sit) :
    ∃ w : ℝ, 0 ≤ w ∧
      FinalOn (hbind (makeP sem oneWorldMeets) (fun m => m.elim (hret none)
        (deliverP sem (fun s' => run (s' 2) (s' 0)) (fun s' => run (s' 3) (s' 1))))) s w (fun _ => True) ∧
      (oneWorldMeets (s 2) (s 3) = true → par (s 2).2.2 + 1 = par (s 0).2.2 →
        par (s 3).2.2 + 1 = par (s 1).2.2 → 0 < w) := by
  classical
  obtain ⟨ι, inst, tag, endS, K, hF, hP, hE, hW⟩ :=
    APFSib.MakeWeightThm.for_the_one_world_the_making_tells_flat_resources_and_from_helpers_at_one_situation_succeeds_with_weight_at_least_a_108th
      sem h1 h2 s
  have hZ := a_path_ending_where_the_continuation_is_never_set_has_the_zero_map (sem := sem)
    (meets := oneWorldMeets) (one_world_off sem h2) (makeP sem oneWorldMeets) s ι tag endS K hF _
    (the_making_sets_its_continuation_only_where_each_helpers_parity_is_changed sem h1 h2 oneWorldMeets s)
  have hper : ∀ p, ∃ w : ℝ, 0 ≤ w ∧
      FinalOn ((tag p).elim (hret none)
        (deliverP sem (fun s' => run (s' 2) (s' 0)) (fun s' => run (s' 3) (s' 1)))) (endS p) w
        (fun v => ∀ ψ, tag p = some ψ → ∃ c0 : ℂ, v = c0 • ψ) ∧
      ((tag p).isSome = true → par (s 2).2.2 + 1 = par (s 0).2.2 → par (s 3).2.2 + 1 = par (s 1).2.2 →
        0 < w ∨ K p = 0) := by
    intro p
    cases htp : tag p with
    | none => exact ⟨0, le_refl 0, final_ret_none (endS p) _, fun h => by simp at h⟩
    | some ψ =>
      obtain ⟨-, cψ, u1, u2, -, hu1, hu2, hψ⟩ := hP p ψ htp
      obtain ⟨w, hw0, hFin, hpos⟩ := deliver_level sem h2 run hrun ψ u1 u2 hu1 hu2 cψ hψ (endS p)
        (fun v => ∀ ψ', some ψ = some ψ' → ∃ c0 : ℂ, v = c0 • ψ') (fun v hv => hv ψ rfl)
      refine ⟨w, hw0, hFin, fun _ hc1 hc2 => ?_⟩
      by_cases hq : par (endS p 2).2.2 = par (s 2).2.2 + 1 ∧ par (endS p 3).2.2 = par (s 3).2.2 + 1
      · left
        apply hpos
        · rw [(hE p).1, hq.1]
          exact hc1.symm
        · rw [(hE p).2, hq.2]
          exact hc2.symm
      · right
        exact hZ p hq
  choose wp hwp0 hwpF hwpg using hper
  obtain ⟨m, hm0, hm⟩ := pos_lower_bound (fun p => if 0 < wp p then wp p else 1) (fun p => by
    show 0 < if 0 < wp p then wp p else 1
    split_ifs with h
    · exact h
    · exact one_pos)
  have hV : ∀ p v, (fun _ : Fin 2 × Fin 2 → ℂ => True) v →
      (fun v => ∀ ψ, tag p = some ψ → ∃ c0 : ℂ, v = c0 • ψ) (K p *ᵥ v) := by
    intro p v _ ψ hψ
    obtain ⟨⟨ρ, hKρ⟩, -⟩ := hP p ψ hψ
    exact ⟨ρ ⬝ᵥ v, by rw [hKρ, vecMulVec_mulVec']⟩
  by_cases hc : oneWorldMeets (s 2) (s 3) = true ∧ par (s 2).2.2 + 1 = par (s 0).2.2 ∧
      par (s 3).2.2 + 1 = par (s 1).2.2
  · refine ⟨1 / 108 * m, by positivity, final_bind (makeP sem oneWorldMeets) _ s ι tag endS K hF hE
      (fun _ => True) (fun p v => ∀ ψ, tag p = some ψ → ∃ c0 : ℂ, v = c0 • ψ) hV
      (fun p => (tag p).isSome = true) (1 / 108) m (le_of_lt hm0) (fun v _ => hW hc.1 v)
      (fun p => ⟨wp p, hwp0 p, fun hg => ?_, hwpF p⟩), fun _ _ _ => by positivity⟩
    rcases hwpg p hg hc.2.1 hc.2.2 with h | h
    · left
      have := hm p
      rwa [if_pos h] at this
    · right
      exact h
  · refine ⟨0 * 0, by norm_num, final_bind (makeP sem oneWorldMeets) _ s ι tag endS K hF hE
      (fun _ => True) (fun p v => ∀ ψ, tag p = some ψ → ∃ c0 : ℂ, v = c0 • ψ) hV
      (fun p => (tag p).isSome = true) 0 0 (le_refl 0) (fun v _ => by
        rw [zero_mul]
        exact Finset.sum_nonneg (fun p _ => by
          split_ifs
          · exact APFOne.ChainThm.sw_nonneg _
          · exact le_refl 0))
      (fun p => ⟨wp p, hwp0 p, fun _ => Or.inl (hwp0 p), hwpF p⟩), fun a b c => absurd ⟨a, b, c⟩ hc⟩

omit sem in
/-- **A walk, then what follows where it is told good.** -/
theorem walk_level {sem : (s : Sit) → Fin 4 → Inst Sit} (W : HProg sem oneWorldMeets Bool)
    (Next : HProg sem oneWorldMeets Ph) (s : Fin 4 → Sit) (ι : Type) [Fintype ι] (tag : ι → Bool)
    (endS : ι → Fin 4 → Sit) (K : ι → M4) (hF : PFormAt W s ι tag endS K)
    (hE : ∀ p, endS p 0 = s 0 ∧ endS p 1 = s 1) (η : ℝ)
    (hW : ∀ v, η * startWeight v ≤ ∑ p, if tag p = true then startWeight (K p *ᵥ v) else 0)
    (wN : (Fin 4 → Sit) → ℝ) (hN0 : ∀ s', 0 ≤ wN s') (hN : ∀ s', FinalOn Next s' (wN s') (fun _ => True))
    (m : ℝ) (hm : 0 ≤ m) (hlow : ∀ p, tag p = true → m ≤ wN (endS p)) :
    FinalOn (hbind W (fun ok => if ok = true then Next else hret none)) s (η * m) (fun _ => True) := by
  refine final_bind W _ s ι tag endS K hF hE (fun _ => True) (fun _ _ => True) (fun _ _ _ => trivial)
    (fun p => tag p = true) η m hm (fun v _ => hW v) (fun p => ?_)
  by_cases ht : tag p = true
  · refine ⟨wN (endS p), hN0 _, fun _ => Or.inl (hlow p ht), ?_⟩
    show FinalOn (if tag p = true then Next else hret none) (endS p) _ _
    rw [if_pos ht]
    exact hN (endS p)
  · refine ⟨0, le_refl 0, fun h => absurd h ht, ?_⟩
    show FinalOn (if tag p = true then Next else hret none) (endS p) _ _
    rw [if_neg ht]
    exact final_ret_none (endS p) _

end Levels

end APFSib.PrepThm
