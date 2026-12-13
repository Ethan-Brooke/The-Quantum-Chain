/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 144
name: APFSeeker_the_energy_statements_for_field_readings_on_the_two_link_sources
title: Energy in the field readings on the two link sources
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 144, Energy144.lean and its original source and build records.
statement: The existing upper-side word detects the zero level of the joint score on the exact supplied pair. It records its native bit at the full price of 143.
-/
import Definitions.Def_APFSeeker_TheEnergyForFieldReadingsOnTheTwoLinkSources

set_option autoImplicit false

namespace Seeker.Energy144

open APFOne APFOne.Quarter APFOne.TubesInSpace APFOne.TheHandOfAPlace

open Seeker.Incidence139

private theorem checkerResidue (r : Bool) (x y : ℤ) :
    Tube143.pattern r x y = Tube143.pattern r (x%4) (y%4) := by
  change hop r (x+1) y - hop r x y = hop r (x%4+1) (y%4) - hop r (x%4) (y%4)
  have e : (x%4+1)%4 = (x+1)%4 := by omega
  simp [hop,cbLinks,hcb,e]

private theorem uniformResidue (r : Bool) (x y : ℤ) :
    Global143.pattern r x y = Global143.pattern r (x%4) (y%4) := by
  have ex : x%4%2=x%2 := by omega
  have ey : y%4%2=y%2 := by omega
  simp [Global143.pattern,Geometry142.pattern,ex,ey]

private theorem patternSign (u c : Bool) (x y : ℤ) :
    Tube143.pattern c x y = Global143.pattern u x y ∨
      Tube143.pattern c x y = -(Global143.pattern u x y) := by
  have table : ∀ (r s : Bool) (a b : Fin 4),
      Tube143.pattern s a.val b.val = Global143.pattern r a.val b.val ∨
      Tube143.pattern s a.val b.val = -(Global143.pattern r a.val b.val) := by decide +kernel
  rw [checkerResidue c x y,uniformResidue u x y]
  simpa [residue,max_eq_left (Int.emod_nonneg x (by decide : (4:ℤ) ≠ 0)),
    max_eq_left (Int.emod_nonneg y (by decide : (4:ℤ) ≠ 0))] using table u c (residue x) (residue y)

/-- At every face of the lattice the two elementary counts agree up to sign,
even with independent choices of the global orientations. -/
theorem countUpToSign (u c : Bool) (n : Fin 3) (p : Place) :
    let a := squareFlux (Sides143.table false u) n p
    let b := squareFlux (Sides143.table true c) n p
    b = a ∨ b = -a := by
  change squareFlux (Patterns139.links (Tube143.pattern c)) n p = squareFlux (Global143.links u) n p ∨ _
  simp only [Global143.links, Patterns139.prescribed]
  by_cases h : n=2
  · simpa [h,Sides143.table,Global143.links,Patterns139.prescribed] using
      patternSign u c p.1 p.2.1
  · simp [h]

/-- The entire array of separately orientation-even elementary readings is equal. -/
theorem localScores {T : Type*} (f : Fin 3 → Place → ZMod 4 → T)
    (even : ∀ n p a, f n p (-a) = f n p a) (u c : Bool) :
    (fun n p => f n p (squareFlux (Sides143.table false u) n p)) =
      fun n p => f n p (squareFlux (Sides143.table true c) n p) := by
  funext n p
  rcases countUpToSign u c n p with e | e
  · rw [e]
  · rw [e,even]

/-- Arbitrary face weights and any finite selection preserve that tie. -/
theorem weightedSum (f : Fin 3 → Place → ZMod 4 → ℝ)
    (even : ∀ n p a, f n p (-a) = f n p a) (u c : Bool)
    (S : Finset (Fin 3 × Place)) (w : Fin 3 × Place → ℝ) :
    (∑ j ∈ S, w j * f j.1 j.2 (squareFlux (Sides143.table false u) j.1 j.2)) =
      ∑ j ∈ S, w j * f j.1 j.2 (squareFlux (Sides143.table true c) j.1 j.2) := by
  apply Finset.sum_congr rfl
  intro j _
  rw [congrFun (congrFun (localScores f even u c) j.1) j.2]

theorem wilsonEven (a : ZMod 4) : wilson (-a) = wilson a := by
  have cases4 : ∀ j : ZMod 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
  rcases cases4 a with h | h | h | h <;> subst a
  · rfl
  · change 1 - (Complex.I ^ (3:ℕ)).re = 1 - (Complex.I ^ (1:ℕ)).re
    norm_num [pow_succ]
  · rfl
  · change 1 - (Complex.I ^ (1:ℕ)).re = 1 - (Complex.I ^ (3:ℕ)).re
    norm_num [pow_succ]

theorem wilsonSum (u c : Bool) (S : Finset (Fin 3 × Place)) (w : Fin 3 × Place → ℝ) :
    (∑ j ∈ S, w j * wilson (squareFlux (Sides143.table false u) j.1 j.2)) =
      ∑ j ∈ S, w j * wilson (squareFlux (Sides143.table true c) j.1 j.2) :=
  weightedSum (fun _ _ a => wilson a) (fun _ _ => wilsonEven) u c S w

/-- Even the full array of these readings cannot predict admission of the
single, already priced upper-side B06 word on both named preparations. -/
theorem noSelector {T : Type*} (f : Fin 3 → Place → ZMod 4 → T)
    (even : ∀ n p a, f n p (-a) = f n p a) (C : NNReal) (hc : 1 ≤ C)
    (hr : Respects C) (budget : 5 ≤ cap C gTwo) (b : Bool) (k : Fin 2) (rev : Bool) :
    ¬ ∃ read : (Fin 3 → Place → T) → Prop, ∀ checker : Bool,
      read (fun n p => f n p (squareFlux (Sides143.table checker rev) n p)) ↔
        Sides143.upper C b k (Sides143.table checker rev) := by
  rintro ⟨read,h⟩
  have same := congrArg read (localScores f even rev rev)
  have yes := (h true).mpr ((Sides143.upperIff C hc hr budget b k true rev).mpr rfl)
  exact Bool.noConfusion ((Sides143.upperIff C hc hr budget b k false rev).mp ((h false).mp (same.mpr yes)))

/-- Giving the predictor the complete earlier projected data of 143 along
with every even local reading still leaves those two inputs equal. -/
theorem withEarlierData {T : Type*} (f : Fin 3 → Place → ZMod 4 → T)
    (even : ∀ n p a, f n p (-a) = f n p a) (C : NNReal) (hc : 1 ≤ C)
    (hr : Respects C) (budget : 5 ≤ cap C gTwo) (b : Bool) (k : Fin 2) (rev : Bool) :
    ¬ ∃ read : _ → (Fin 3 → Place → T) → Prop, ∀ checker : Bool,
      read (Source143.observed (Sides143.table checker rev) b k)
        (fun n p => f n p (squareFlux (Sides143.table checker rev) n p)) ↔
        Sides143.upper C b k (Sides143.table checker rev) := by
  rintro ⟨read,accepts⟩
  apply noSelector f even C hc hr budget b k rev
  refine ⟨read (Source143.observed (Sides143.table false rev) b k), ?_⟩
  intro checker
  rw [Source143.common (Sides143.table false rev) (Sides143.table checker rev) b k]
  exact accepts checker

theorem jointScoreValue (checker rev : Bool) :
    jointScore checker rev = if checker then 0 else 2 := by
  have flux : let F := squareFlux (Sides143.table checker rev)
      F 2 (0,2,0) + F 2 (0,4,0) = if checker then (0:ZMod 4) else 2 := by
    cases checker <;> cases rev <;> decide +kernel
  unfold jointScore
  dsimp only at flux ⊢
  rw [flux]
  cases checker
  · change 1 - (Complex.I ^ (2:ℕ)).re = 2
    norm_num
  · change 1 - (Complex.I ^ (0:ℕ)).re = 0
    norm_num

/-- The existing upper-side word detects the zero level of the joint score on
the exact supplied pair. It records its native bit at the full price of 143. -/
theorem upperByJointScore (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (budget : 5 ≤ cap C gTwo) (b : Bool) (k : Fin 2) (checker rev : Bool) :
    Sides143.upper C b k (Sides143.table checker rev) ↔ jointScore checker rev = 0 := by
  rw [Sides143.upperIff C hc hr budget b k checker rev,jointScoreValue]
  cases checker <;> norm_num

end Seeker.Energy144
