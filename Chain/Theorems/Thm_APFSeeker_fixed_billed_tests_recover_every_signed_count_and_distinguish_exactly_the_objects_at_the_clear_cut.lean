/-
name: APFSeeker_fixed_billed_tests_recover_every_signed_count_and_distinguish_exactly_the_objects_at_the_clear_cut
title: Fixed billed tests recover every signed count, and distinguish exactly the objects at the clear cut
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 367, 23 December 2026, Ethan's P11 assignment. Master 76b141c58995, BASIS 71. Closet seeker/367-p11-bills-20261223, message 367; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: A fixed set of 2n billed questions recovers signed multiplicities. On clear individual launches equality is exactly agreement of all paid futures.
note: Bears on P11, which stays counted. Rebuilt held-ring world. No assumption of a physical selector of the greatest draw.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_on_the_rebuilt_occupant_a_completed_comparison_uses_the_greatest_admitted_draw_and_its_whole_bill

set_option autoImplicit false

namespace Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant
open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld
open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt
open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

variable {n : ℕ}

variable (δ : NNReal)

/-- Signed counts are all that enter the centred comparison bill. -/
theorem table_signed (P : List (Outs n)) (e : Outs n) :
    tab δ [] P e = (δ : ℝ) / 2 * ∑ i : Rd n,
      (if e i then (oriented P i : ℝ) else -(oriented P i : ℝ)) := by
  induction P with
  | nil => simp [tab, oriented]
  | cons p P ih =>
    change cash δ [] e p - (δ : ℝ) * n + tab δ [] P e = _
    rw [centered, ih, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have os : oriented (p :: P) i = (if p i then 1 else -1) + oriented P i := rfl
    rw [os]
    cases hx : e i <;> cases hy : p i <;> simp <;> ring

/-- The bill difference with exactly one output reversed isolates that coordinate. -/
theorem bill_difference (P : List (Outs n)) (j : Rd n) :
    tab δ [] P (high n) - tab δ [] P (lower j) = (δ : ℝ) * (oriented P j : ℝ) := by
  rw [table_signed, table_signed, ← mul_sub, ← Finset.sum_sub_distrib]
  have hs : ∀ i : Rd n, (if high n i then (oriented P i : ℝ) else -(oriented P i : ℝ)) -
      (if lower j i then (oriented P i : ℝ) else -(oriented P i : ℝ)) =
        if i = j then 2 * (oriented P i : ℝ) else 0 := by
    intro i
    by_cases h : i = j <;> simp [high, lower, h]
    ring
  simp only [hs, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

variable (hd : 0 < δ)
include hd

/-- Exactly 2n fixed comparisons suffice. The omitted difference is obtained from the total. -/
theorem invert (j : Rd n) (P : List (Outs n)) :
    reconstruct δ j (prices δ j P) = fun i => (oriented P i : ℝ) := by
  have nz : (δ : ℝ) ≠ 0 := (show 0 < (δ : ℝ) by exact_mod_cast hd).ne'
  have diff : ∀ i, i ≠ j → (prices δ j P j - prices δ j P i) / (δ : ℝ) =
      (oriented P i : ℝ) := by
    intro i h
    simp only [prices, panel, if_true, if_neg h, bill_difference]
    field_simp
  funext i
  by_cases h : i = j
  · subst i
    have hh : 2 * prices δ j P j / (δ : ℝ) = ∑ k : Rd n, (oriented P k : ℝ) := by
      simp only [prices, panel, table_signed, high, if_true]
      field_simp
    simp only [reconstruct, if_true, hh]
    have he := Finset.sum_congr (s₁ := Finset.univ.erase j) rfl
      (fun k hk => diff k (Finset.mem_erase.mp hk).1)
    rw [he, sub_eq_iff_eq_add, add_comm]
    exact (Finset.sum_erase_add Finset.univ (fun k : Rd n => (oriented P k : ℝ))
      (Finset.mem_univ j)).symm
  · simpa only [reconstruct, if_neg h] using diff i h

theorem families (j : Rd n) (P Q : List (Outs n)) :
    prices δ j P = prices δ j Q ↔ oriented P = oriented Q := by
  constructor
  · intro h
    have ht := congrArg (reconstruct δ j) h
    rw [invert δ hd, invert δ hd] at ht
    funext i
    exact_mod_cast congrFun ht i
  · intro h
    funext i
    simp only [prices, table_signed, h]

/-- At an individual clear cut, these billed readings and the original paid futures
separate exactly the same states. The observer does not have to guess a phase. -/
theorem profile (m : Made) (C : ℕ → NNReal) (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g)
    (j : Rd n) (x y : Bare m n) :
    prices δ j [reads m x] = prices δ j [reads m y] ↔ CtM m δ C n x.1 = CtM m δ C n y.1 := by
  rw [families δ hd]
  constructor
  · intro h
    have he : reads m x = reads m y := by
      funext i
      have hi := congrFun h i
      cases hx : reads m x i <;> cases hy : reads m y i <;> simp [oriented, hx, hy] at hi ⊢
    have ho := what_reads_alike_is_one_object m δ C x.1 y.1 x.2 y.2 he
    have hh := congrArg (Quot.lift (fun z => CtM m δ C n z) fun _ _ h => h) ho
    exact hh
  · intro h
    have he : reads m x = reads m y :=
      funext fun i => each_reading_is_fixed m δ C hC n i x.1 y.1 h
    rw [he]

end Seeker.Bill367
