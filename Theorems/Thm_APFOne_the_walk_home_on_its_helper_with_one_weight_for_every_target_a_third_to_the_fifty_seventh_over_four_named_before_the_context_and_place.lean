/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 323, 2026-12-01; not gated, not reviewed)
name: APFOne_the_walk_home_on_its_helper_with_one_weight_for_every_target_a_third_to_the_fifty_seventh_over_four_named_before_the_context_and_place
title: The walk home on its helper with one weight for every target: a third to the fifty-seventh, over four, named
 before the context and place
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-01 08:09 Pacific: "Proceed". Sib's MSG_337 (08:06), section 2, her ask:
 "one η above nought such that for every c and P there is a walk W with the same five clauses". Pass 321's
 the_walk_home_on_its_helper (row 222) and its proof, whose last step names the weight; pass 318's lemmas.
status: THEOREMS, from the files named. The proof is pass 321's, with the weight named first.
statement: number i is the walker (2 or 3); for every sem whose instruments 1 and 2 are the one world's x-reading and
 quarter word, and every rule of meeting:
 1. the_walk_home_on_its_helper_at_a_named_weight: for every context c and place P there is a program W such that,
    from every situation s, W has a form (row 203's) with every number but i ending where it began; every path's
    map one on the other helper beside a map on i; every path told good ending with i at c and P; and the good
    paths weighing at least (1/3)^57 · 1/4 of every start on the helpers' corners.
 2. the_walk_home_on_its_helper_with_one_weight_for_every_target: there is one η above nought such that for every c
    and P there is such a W, with the five clauses and the weight η.
note: Row 222 gives its weight after c and P are named. This gives one weight before them, as Sib asks; the number is
 the one pass 321's NOTE gave. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_the_walk_home_with_each_paths_map_one_on_the_other_helper_beside_a_map_on_the_walker

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.CZResourceThm APFSib.Fragment APFSib.ResWorld APFSib.ResWorldThm
  APFSib.ResRetry APFSib.HelperProg APFSib.HelperProgThm APFOne.Walks APFOne.WalkProg APFOne.WalkThm APFOne.WalkProgThm
  APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw APFOne.Plane APFOne.PlaneThm
  APFOne.Home APFOne.HomeThm APFOne.HomeOnThm

namespace APFOne.HomeFixedThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- **The walk home on its helper at a named weight.** For every context and place, a walk whose good paths weigh at
least a third to the fifty-seventh, over four, of every start. -/
theorem the_walk_home_on_its_helper_at_a_named_weight (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (meets : Sit → Sit → Bool) (i : Fin 4) (hi : i = 2 ∨ i = 3) (c : Fin 3) (P : V3) :
    ∃ W : HProg sem meets Bool, ∀ s : Fin 4 → Sit, ∃ (ι : Type) (_ : Fintype ι)
      (tag : ι → Bool) (endS : ι → Fin 4 → Sit) (K : ι → M4), PFormAt W s ι tag endS K ∧
      (∀ p j, j ≠ i → endS p j = s j) ∧ (∀ p, ∃ k : Matrix (Fin 2) (Fin 2) ℂ, K p = onHelper i k) ∧
      (∀ p, tag p = true → (endS p i).2 = (c, P)) ∧
      ∀ v, (1 / 3 : ℝ) ^ 57 * (1 / 2) * (1 / 2) * startWeight v ≤
        ∑ p, if tag p = true then startWeight (K p *ᵥ v) else 0 := by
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
  refine ⟨fun kc s => walkThen sem meets (holdPol 1)
    (fun y => decide (y.2.2.x = P.x) || decide (RA (s i) ≤ |((y.2.2.x - P.x : ℤ) : ℝ)|)) i QB (nA (s i)) kc s,
    fun s => ?_⟩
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

/-- **One weight for every target,** as Sib asks: one η above nought, named before the context and place. -/
theorem the_walk_home_on_its_helper_with_one_weight_for_every_target (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (meets : Sit → Sit → Bool) (i : Fin 4) (hi : i = 2 ∨ i = 3) :
    ∃ η : ℝ, 0 < η ∧ ∀ (c : Fin 3) (P : V3), ∃ W : HProg sem meets Bool, ∀ s : Fin 4 → Sit, ∃ (ι : Type) (_ : Fintype ι)
      (tag : ι → Bool) (endS : ι → Fin 4 → Sit) (K : ι → M4), PFormAt W s ι tag endS K ∧
      (∀ p j, j ≠ i → endS p j = s j) ∧ (∀ p, ∃ k : Matrix (Fin 2) (Fin 2) ℂ, K p = onHelper i k) ∧
      (∀ p, tag p = true → (endS p i).2 = (c, P)) ∧
      ∀ v, η * startWeight v ≤ ∑ p, if tag p = true then startWeight (K p *ᵥ v) else 0 :=
  ⟨(1 / 3 : ℝ) ^ 57 * (1 / 2) * (1 / 2), by positivity,
    fun c P => the_walk_home_on_its_helper_at_a_named_weight sem h1 h2 meets i hi c P⟩

end APFOne.HomeFixedThm
