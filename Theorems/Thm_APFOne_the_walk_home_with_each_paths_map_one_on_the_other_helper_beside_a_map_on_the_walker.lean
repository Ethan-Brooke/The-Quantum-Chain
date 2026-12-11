/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 321, 2026-12-01; not gated, not reviewed)
name: APFOne_the_walk_home_with_each_paths_map_one_on_the_other_helper_beside_a_map_on_the_walker
title: The walk home, with each path's map one on the other helper beside a map on the walker
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-01 07:02 Pacific: "She's building it". Sib's MSG_330 (06:59), ask 1: with
 the register held, the walk home's maps must be one on helper 2 beside a map on helper 3, and the mirror. Pass 318's
 the_walk_home and its steps (walk_weight_all, tellGood_form_all), typed again here with that carried through; pass
 316's onHelper.
status: THEOREMS, from the files named.
statement:
 1. kron_mul2, kron_one_one2, onHelper_mul, onHelper_one: products of maps on one helper are maps on that helper, and
    one is one on either.
 2. walk_weight_on, tellGood_form_on: pass 318's walk_weight_all and tellGood_form_all, with each path's map a map on
    the walker's helper alone carried through.
 3. the_walk_home_on_its_helper: pass 318's the_walk_home, with one more clause: each path's map is onHelper i k for
    some map k on the walker, so it is one on the other helper.
note: Nothing filed changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_from_every_start_a_helpers_walk_home_ends_at_any_context_and_place_with_one_weight_above_nought_and_every_other_number_stays

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.CZResourceThm APFSib.Fragment APFSib.ResWorld APFSib.ResWorldThm
  APFSib.ResRetry APFSib.HelperProg APFSib.HelperProgThm APFOne.Walks APFOne.WalkProg APFOne.WalkThm APFOne.WalkProgThm
  APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw APFOne.Plane APFOne.PlaneThm
  APFOne.Home APFOne.HomeThm

namespace APFOne.HomeOnThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

theorem kron_mul2 (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    APFTarget.kron A B * APFTarget.kron C D = APFTarget.kron (A * C) (B * D) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [APFTarget.kron, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

theorem kron_one_one2 : APFTarget.kron (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [APFTarget.kron, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem onHelper_mul (i : Fin 4) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    onHelper i A * onHelper i B = onHelper i (A * B) := by
  unfold onHelper
  split_ifs <;> rw [kron_mul2] <;> simp

theorem onHelper_one (i : Fin 4) : onHelper i 1 = 1 := by
  unfold onHelper
  split_ifs <;> exact kron_one_one2

theorem walk_weight_on (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (meets : Sit → Sit → Bool) (pol stop : Sit → Bool) (i : Fin 4) (hi : i = 2 ∨ i = 3)
    (Q : HProg sem meets Bool) (f : Sit → ℝ) (G : Sit → Prop)
    (hQ : ∀ s : Fin 4 → Sit, ∃ (ι : Type) (_ : Fintype ι) (tag : ι → Bool) (endS : ι → Fin 4 → Sit) (K : ι → M4),
      PFormAt Q s ι tag endS K ∧ (∀ p j, j ≠ i → endS p j = s j) ∧ (∀ p, ∃ k : Matrix (Fin 2) (Fin 2) ℂ, K p = onHelper i k) ∧ (∀ p, tag p = true → G (endS p i)) ∧
      ∀ v, f (s i) * startWeight v ≤ ∑ p, if tag p = true then startWeight (K p *ᵥ v) else 0)
    (n : ℕ) (s : Fin 4 → Sit) :
    ∃ (ι : Type) (_ : Fintype ι) (tag : ι → Bool) (endS : ι → Fin 4 → Sit) (K : ι → M4),
      PFormAt (walkThen sem meets pol stop i Q n) s ι tag endS K ∧ (∀ p j, j ≠ i → endS p j = s j) ∧ (∀ p, ∃ k : Matrix (Fin 2) (Fin 2) ℂ, K p = onHelper i k) ∧
      (∀ p, tag p = true → G (endS p i)) ∧
      ∀ v, stopExp (numWalk pol) stop f n (s i) * startWeight v ≤
        ∑ p, if tag p = true then startWeight (K p *ᵥ v) else 0 := by
  induction n generalizing s with
  | zero => exact hQ s
  | succ n ih =>
    choose ι hι tag endS K hF hS hO hG hW using ih
    by_cases hst : stop (s i) = true
    · obtain ⟨ι0, h0, tag0, endS0, K0, hF0, hS0, hO0, hG0, hW0⟩ := hQ s
      refine ⟨ι0, h0, tag0, endS0, K0, form_congr _ _ s (fun kc => ?_) _ _ _ _ hF0, hS0, hO0, hG0, fun v => ?_⟩
      · rw [walkThen_succ, if_pos hst]
      · rw [stopExp_succ, if_pos hst]; exact hW0 v
    · have hst' : stop (s i) = false := by simpa using hst
      have hstay : ∀ (a : Fin 4) (j : Fin (sem (s i) a).n) (p : ι (Function.update s i ((sem (s i) a).next j)))
          (m : Fin 4), m ≠ i → endS _ p m = s m := by
        intro a j p m hm
        rw [hS _ p m hm, Function.update_of_ne hm]
      have hsum : ∀ (a : Fin 4) (v : Fin 2 × Fin 2 → ℂ),
          ∑ j : Fin (sem (s i) a).n, stopExp (numWalk pol) stop f n ((sem (s i) a).next j) *
            startWeight (onHelper i ((sem (s i) a).K j) *ᵥ v) ≤
          ∑ x : (Σ j : Fin (sem (s i) a).n, ι (Function.update s i ((sem (s i) a).next j))),
            if tag _ x.2 = true then startWeight ((K _ x.2 * onHelper i ((sem (s i) a).K x.1)) *ᵥ v) else 0 := by
        intro a v
        rw [Fintype.sum_sigma]
        refine Finset.sum_le_sum (fun j _ => ?_)
        have := hW (Function.update s i ((sem (s i) a).next j)) (onHelper i ((sem (s i) a).K j) *ᵥ v)
        rw [Function.update_self] at this
        refine this.trans (le_of_eq (Finset.sum_congr rfl (fun p _ => ?_)))
        rw [Matrix.mulVec_mulVec]
      by_cases hp : pol (s i) = true
      · refine ⟨Σ j : Fin (sem (s i) 2).n, ι (Function.update s i ((sem (s i) 2).next j)), inferInstance,
          fun x => tag _ x.2, fun x => endS _ x.2, fun x => K _ x.2 * onHelper i ((sem (s i) 2).K x.1),
          form_congr _ _ s (fun kc => by rw [walkThen_succ, if_neg hst, if_pos hp]) _ _ _ _
            (form_act i (fun _ => (2 : Fin 4)) (fun _ _ => walkThen sem meets pol stop i Q n) s
              (fun j => onHelper i ((sem (s i) 2).K j)) (fun j => onWay4_helper i hi _) _ _ _ _
              (fun j => hF _)), fun x m hm => hstay 2 x.1 x.2 m hm,
          fun x => by
            obtain ⟨k, hk⟩ := hO _ x.2
            exact ⟨k * (sem (s i) 2).K x.1, by beta_reduce; rw [hk, onHelper_mul]⟩,
          fun x hx => hG _ x.2 hx, fun v => ?_⟩
        refine le_trans (le_of_eq ?_) (hsum 2 v)
        rw [step_q sem h2 i hi, stopExp_succ, if_neg (by simp [hst'])]
        exact congrArg (· * startWeight v) (numWalk_step_q pol _ _ hp)
      · have hp' : pol (s i) = false := by simpa using hp
        refine ⟨Σ j : Fin (sem (s i) 1).n, ι (Function.update s i ((sem (s i) 1).next j)), inferInstance,
          fun x => tag _ x.2, fun x => endS _ x.2, fun x => K _ x.2 * onHelper i ((sem (s i) 1).K x.1),
          form_congr _ _ s (fun kc => by rw [walkThen_succ, if_neg hst, if_neg hp]) _ _ _ _
            (form_act i (fun _ => (1 : Fin 4)) (fun _ _ => walkThen sem meets pol stop i Q n) s
              (fun j => onHelper i ((sem (s i) 1).K j)) (fun j => onWay4_helper i hi _) _ _ _ _
              (fun j => hF _)), fun x m hm => hstay 1 x.1 x.2 m hm,
          fun x => by
            obtain ⟨k, hk⟩ := hO _ x.2
            exact ⟨k * (sem (s i) 1).K x.1, by beta_reduce; rw [hk, onHelper_mul]⟩,
          fun x hx => hG _ x.2 hx, fun v => ?_⟩
        refine le_trans (le_of_eq ?_) (hsum 1 v)
        rw [step_x sem h1 i hi, stopExp_succ, if_neg (by simp [hst'])]
        exact congrArg (· * startWeight v) (numWalk_step_x pol _ _ hp')

theorem tellGood_form_on (sem : (s : Sit) → Fin 4 → Inst Sit) (meets : Sit → Sit → Bool) (good : Sit → Bool)
    (G : Sit → Prop) (hG : ∀ y, good y = true → G y) (i : Fin 4) (s : Fin 4 → Sit) :
    ∃ (ι : Type) (_ : Fintype ι) (tag : ι → Bool) (endS : ι → Fin 4 → Sit) (K : ι → M4),
      PFormAt (tellGood sem meets good i) s ι tag endS K ∧ (∀ p j, j ≠ i → endS p j = s j) ∧ (∀ p, ∃ k : Matrix (Fin 2) (Fin 2) ℂ, K p = onHelper i k) ∧
      (∀ p, tag p = true → G (endS p i)) ∧
      ∀ v, ind good (s i) * startWeight v ≤ ∑ p, if tag p = true then startWeight (K p *ᵥ v) else 0 := by
  refine ⟨Unit, inferInstance, fun _ => good (s i), fun _ => s, fun _ => 1,
    form_congr _ _ s (fun kc => rfl) _ _ _ _ (form_ret (good (s i)) s), fun _ _ _ => rfl,
    fun _ => ⟨1, (onHelper_one i).symm⟩, fun _ h => hG _ h, fun v => ?_⟩
  simp only [ind, Finset.univ_unique, Finset.sum_singleton, Matrix.one_mulVec]
  split_ifs <;> simp

theorem ind_nonneg_on {X : Type} (b : X → Bool) (x : X) : 0 ≤ ind b x := by
  unfold ind; split_ifs <;> norm_num

/-- **The walk home, its maps on its helper alone.** As `the_walk_home`, and each path's map is one on the other
helper beside a map on the walker. For helper 2 or 3, every context `c` and place `P`: one program, and one weight above nought,
such that from every situation the program has a form whose paths told good end with the helper at `c` and `P`,
whose every other number stays where it was, and whose paths told good weigh at least that weight of every start. -/
theorem the_walk_home_on_its_helper (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (meets : Sit → Sit → Bool) (i : Fin 4) (hi : i = 2 ∨ i = 3) (c : Fin 3) (P : V3) :
    ∃ (η : ℝ) (W : HProg sem meets Bool), 0 < η ∧ ∀ s : Fin 4 → Sit, ∃ (ι : Type) (_ : Fintype ι)
      (tag : ι → Bool) (endS : ι → Fin 4 → Sit) (K : ι → M4), PFormAt W s ι tag endS K ∧
      (∀ p j, j ≠ i → endS p j = s j) ∧ (∀ p, ∃ k : Matrix (Fin 2) (Fin 2) ℂ, K p = onHelper i k) ∧ (∀ p, tag p = true → (endS p i).2 = (c, P)) ∧
      ∀ v, η * startWeight v ≤ ∑ p, if tag p = true then startWeight (K p *ᵥ v) else 0 := by
  have hsw := APFOne.ChainThm.sw_nonneg
  -- the end told good is home
  have hG : ∀ y : Sit, atHome c P y = true → y.2 = (c, P) := by
    intro y hy
    simp only [atHome, decide_eq_true_eq] at hy
    obtain ⟨e1, e2, e3, e4⟩ := hy
    exact Prod.ext e1 (V3.ext e2 e3 e4)
  -- stage C: from near home, the way home
  set QC := walkThen sem meets (homePol P) (atHome c P) i (tellGood sem meets (atHome c P) i) 57 with hQC
  set gC : Sit → ℝ := fun y => (1 / 3 : ℝ) ^ 57 * ind (fun y => decide (y.2.2.x = P.x) && inDisc P.y P.z y) y
    with hgC
  have hC : ∀ s : Fin 4 → Sit, ∃ (ι : Type) (_ : Fintype ι) (tag : ι → Bool) (endS : ι → Fin 4 → Sit)
      (K : ι → M4), PFormAt QC s ι tag endS K ∧ (∀ p j, j ≠ i → endS p j = s j) ∧ (∀ p, ∃ k : Matrix (Fin 2) (Fin 2) ℂ, K p = onHelper i k) ∧
      (∀ p, tag p = true → (endS p i).2 = (c, P)) ∧
      ∀ v, gC (s i) * startWeight v ≤ ∑ p, if tag p = true then startWeight (K p *ᵥ v) else 0 := by
    intro s
    obtain ⟨ι, hι, tag, endS, K, hF, hS, hO, hT, hW⟩ := walk_weight_on sem h1 h2 meets (homePol P) (atHome c P) i hi
      (tellGood sem meets (atHome c P) i) (ind (atHome c P)) (fun y => y.2 = (c, P))
      (tellGood_form_on sem meets (atHome c P) _ hG i) 57 s
    refine ⟨ι, hι, tag, endS, K, hF, hS, hO, hT, fun v => le_trans (mul_le_mul_of_nonneg_right ?_ (hsw v)) (hW v)⟩
    simp only [hgC, ind]
    split_ifs with hn
    · simp only [Bool.and_eq_true, decide_eq_true_eq, inDisc] at hn
      simpa using home_from_near c P (s i) hn.1 hn.2
    · simpa using stopExp_nonneg (numWalk (homePol P)) (atHome c P) (numWalk_nonneg _) _ (ind_nonneg_on _) 57 (s i)
  -- stage B: holding the first axis, into the disc
  choose RB nB hRB using fun y => the_other_two_coordinates_come_near P.y P.z y (1 / 2) (by norm_num)
  set QB : HProg sem meets Bool := fun kc s => walkThen sem meets (holdPol 0)
    (fun y => inDisc P.y P.z y || decide (RB (s i) ≤ roundPot P.y P.z y)) i QC (nB (s i)) kc s with hQB
  set gB : Sit → ℝ := fun y => (1 / 3 : ℝ) ^ 57 * (1 / 2) * ind (fun y => decide (y.2.2.x = P.x)) y with hgB
  have hB : ∀ s : Fin 4 → Sit, ∃ (ι : Type) (_ : Fintype ι) (tag : ι → Bool) (endS : ι → Fin 4 → Sit)
      (K : ι → M4), PFormAt QB s ι tag endS K ∧ (∀ p j, j ≠ i → endS p j = s j) ∧ (∀ p, ∃ k : Matrix (Fin 2) (Fin 2) ℂ, K p = onHelper i k) ∧
      (∀ p, tag p = true → (endS p i).2 = (c, P)) ∧
      ∀ v, gB (s i) * startWeight v ≤ ∑ p, if tag p = true then startWeight (K p *ᵥ v) else 0 := by
    intro s
    obtain ⟨ι, hι, tag, endS, K, hF, hS, hO, hT, hW⟩ := walk_weight_on sem h1 h2 meets (holdPol 0)
      (fun y => inDisc P.y P.z y || decide (RB (s i) ≤ roundPot P.y P.z y)) i hi QC gC (fun y => y.2 = (c, P))
      hC (nB (s i)) s
    refine ⟨ι, hι, tag, endS, K, form_congr _ _ s (fun kc => rfl) _ _ _ _ hF, hS, hO, hT,
      fun v => le_trans (mul_le_mul_of_nonneg_right ?_ (hsw v)) (hW v)⟩
    have hgC0 : ∀ y, 0 ≤ gC y := fun y => mul_nonneg (by positivity) (ind_nonneg_on _ _)
    by_cases hx : (s i).2.2.x = P.x
    · have e : stopExp (numWalk (holdPol 0)) (fun y => inDisc P.y P.z y || decide (RB (s i) ≤ roundPot P.y P.z y))
          gC (nB (s i)) (s i) = stopExp (numWalk (holdPol 0))
            (fun y => inDisc P.y P.z y || decide (RB (s i) ≤ roundPot P.y P.z y))
            (fun y => (1 / 3 : ℝ) ^ 57 * ind (inDisc P.y P.z) y + 0 * ind (inDisc P.y P.z) y) (nB (s i)) (s i) := by
        refine stopExp_congr_on _ _ (fun y => y.2.2.x = P.x) (fun y hy j => (x_kept y j).trans hy) _ _
          (fun y hy => ?_) _ _ hx
        simp only [hgC, ind, hy, decide_true, Bool.true_and]
        ring
      rw [e, stopExp_lin]
      have := hRB (s i)
      simp only [hgB, ind, hx, decide_true, if_true]
      nlinarith [show (0 : ℝ) < (1 / 3) ^ 57 by positivity]
    · simp only [hgB, ind, hx, decide_false, Bool.false_eq_true, if_false, mul_zero]
      exact stopExp_nonneg _ _ (numWalk_nonneg _) _ hgC0 _ _
  -- stage A: holding the second axis, the first coordinate to P's
  choose RA nA hRA using fun y => the_first_coordinate_reaches_any_value P.x y (1 / 2) (by norm_num)
  refine ⟨(1 / 3 : ℝ) ^ 57 * (1 / 2) * (1 / 2), fun kc s => walkThen sem meets (holdPol 1)
    (fun y => decide (y.2.2.x = P.x) || decide (RA (s i) ≤ |((y.2.2.x - P.x : ℤ) : ℝ)|)) i QB (nA (s i)) kc s,
    by positivity, fun s => ?_⟩
  obtain ⟨ι, hι, tag, endS, K, hF, hS, hO, hT, hW⟩ := walk_weight_on sem h1 h2 meets (holdPol 1)
    (fun y => decide (y.2.2.x = P.x) || decide (RA (s i) ≤ |((y.2.2.x - P.x : ℤ) : ℝ)|)) i hi QB gB
    (fun y => y.2 = (c, P)) hB (nA (s i)) s
  refine ⟨ι, hι, tag, endS, K, form_congr _ _ s (fun kc => rfl) _ _ _ _ hF, hS, hO, hT,
    fun v => le_trans (mul_le_mul_of_nonneg_right ?_ (hsw v)) (hW v)⟩
  have e : stopExp (numWalk (holdPol 1))
      (fun y => decide (y.2.2.x = P.x) || decide (RA (s i) ≤ |((y.2.2.x - P.x : ℤ) : ℝ)|)) gB (nA (s i)) (s i) =
      (1 / 3 : ℝ) ^ 57 * (1 / 2) * stopExp (numWalk (holdPol 1))
        (fun y => decide (y.2.2.x = P.x) || decide (RA (s i) ≤ |((y.2.2.x - P.x : ℤ) : ℝ)|))
        (ind (fun y => decide (y.2.2.x = P.x))) (nA (s i)) (s i) +
      0 * stopExp (numWalk (holdPol 1))
        (fun y => decide (y.2.2.x = P.x) || decide (RA (s i) ≤ |((y.2.2.x - P.x : ℤ) : ℝ)|))
        (ind (fun y => decide (y.2.2.x = P.x))) (nA (s i)) (s i) := by
    have hf : gB = fun y => (1 / 3 : ℝ) ^ 57 * (1 / 2) * ind (fun y => decide (y.2.2.x = P.x)) y +
        0 * ind (fun y => decide (y.2.2.x = P.x)) y := by
      funext y
      simp only [hgB]
      ring
    rw [hf, stopExp_lin]
  rw [e]
  have := hRA (s i)
  nlinarith [show (0 : ℝ) < (1 / 3) ^ 57 by positivity]

end APFOne.HomeOnThm
