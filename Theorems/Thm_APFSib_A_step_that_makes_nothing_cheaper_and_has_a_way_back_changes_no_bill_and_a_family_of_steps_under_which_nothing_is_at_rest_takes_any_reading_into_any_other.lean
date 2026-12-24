/-
name: APFSib_A_step_that_makes_nothing_cheaper_and_has_a_way_back_changes_no_bill_and_a_family_of_steps_under_which_nothing_is_at_rest_takes_any_reading_into_any_other
title: A step that makes nothing cheaper and has a way back changes no bill, and a family of steps under which nothing is at rest takes any reading into any other
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, call 8 and record 193 tested (Closet sib/Research/Held_rings_tested_2026-12-23 and What_a_hold_is_2026-12-23), 23 December 2026, 17:55 and 18:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 a_free_step_with_a_way_back_is_a_rearrangement, so_it_changes_no_bill, a_way_back_is_not_enough, no_cheaper_is_not_enough, nothing_at_rest_is_any_reading_into_any_other, one_piece_from_nothing_at_rest.
note: Two readings are used: that a record drawn after a step tells something of one record before it, and that which output is which is a distinction. By Auditor 308 record 250 does not by itself give the second. Call 8 and record 193 stay in the count, and no saving is claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AQuestionOneRecordSettlesAStepThatMakesNothingCheaperAndAFamilyOfStepsWithNothingAtRest
import Theorems.Thm_APFSib_A_step_on_the_readings_that_changes_no_bill_of_two_readings_is_a_rearrangement_of_the_outputs_with_each_turned_over_or_not_and_has_a_way_back
import Definitions.Def_APFSib_WhatTwoReadingsHaveAlikeAStepThatChangesNoBillAndAStepThatKeepsTheWayRound

set_option autoImplicit false

namespace APFSib.FromTheDefinition

open APFSib.RingsFromTheKnock APFSib.HoldFromTheBill

variable {S : Type*}

/-- **1. From the definition of a hold.** A step that costs nothing, makes nothing cheaper, and has a way back is a rearrangement of the
outputs, each turned over or not. -/
theorem a_free_step_with_a_way_back_is_a_rearrangement [Finite S] (f g : (S → Bool) → S → Bool) (h : NoCheaper f)
    (hg : ∀ o, f (g o) = o) : ∃ (π : Equiv.Perm S) (s : S → Bool), f = turn π s := by
  classical
  choose τ hτ using h
  -- the one output that decides `p` does decide it
  have both : ∀ p, f (fun _ => false) p ≠ f (fun _ => true) p := fun p he => by
    have all : ∀ o, f o p = f (fun _ => false) p := fun o => by
      cases ho : o (τ p)
      · exact hτ p o (fun _ => false) ho
      · rw [he]; exact hτ p o (fun _ => true) ho
    have h1 := all (g fun _ => false)
    have h2 := all (g fun _ => true)
    rw [hg] at h1 h2; rw [← h1] at h2; exact absurd h2 (by decide)
  have form : ∀ o p, f o p = xor (o (τ p)) (f (fun _ => false) p) := fun o p => by
    cases ho : o (τ p)
    · rw [Bool.false_xor]; exact hτ p o (fun _ => false) ho
    · rw [show f o p = f (fun _ => true) p from hτ p o (fun _ => true) ho, Bool.true_xor]
      have := both p; revert this
      cases f (fun _ => false) p <;> cases f (fun _ => true) p <;> decide
  have inj : Function.Injective τ := fun p p' hp => by
    by_contra hne
    have h0 := hg fun _ => false
    have h1 := hg fun q => decide (q = p)
    have a := form (g fun _ => false) p
    have b := form (g fun _ => false) p'
    have c := form (g fun q => decide (q = p)) p
    have d := form (g fun q => decide (q = p)) p'
    rw [h0] at a b; rw [h1] at c d; rw [← hp] at b d
    change false = _ at a; change false = _ at b
    simp only [decide_true, decide_eq_false (Ne.symm hne)] at c d
    revert a b c d
    cases g (fun _ => false) (τ p) <;> cases g (fun q => decide (q = p)) (τ p) <;> cases f (fun _ => false) p <;>
      cases f (fun _ => false) p' <;> decide
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 inj), f fun _ => false, funext fun o => funext fun p => form o p⟩

/-- **2. So a hold changes no bill.** -/
theorem so_it_changes_no_bill [Fintype S] (f g : (S → Bool) → S → Bool) (h : NoCheaper f) (hg : ∀ o, f (g o) = o) :
    KeepsTheBill f := by
  obtain ⟨π, s, rfl⟩ := a_free_step_with_a_way_back_is_a_rearrangement f g h hg
  exact a_rearrangement_changes_no_bill π s

/-- And the other way: a step that changes no bill makes nothing cheaper. -/
theorem and_a_step_that_changes_no_bill_makes_nothing_cheaper [Fintype S] (f : (S → Bool) → S → Bool) (h : KeepsTheBill f) :
    NoCheaper f := by
  obtain ⟨π, s, rfl⟩ := a_step_that_changes_no_bill_is_a_rearrangement f h
  exact fun p => ⟨π p, fun o o' hp => by simp [turn, hp]⟩

theorem a_way_back_is_not_enough : (∀ o, tellsWhetherTheyAgree (tellsWhetherTheyAgree o) = o) ∧ ¬ NoCheaper tellsWhetherTheyAgree := by
  refine ⟨by decide, fun h => ?_⟩
  obtain ⟨p, hp⟩ := h 1
  revert hp; revert p; decide

/-- And this one makes nothing cheaper, and loses an output. -/
theorem no_cheaper_is_not_enough : NoCheaper (fun (o : Fin 2 → Bool) (_ : Fin 2) => o 0) ∧
    ¬ ∃ g : (Fin 2 → Bool) → Fin 2 → Bool, ∀ o, (fun _ : Fin 2 => g o 0) = o := by
  refine ⟨fun _ => ⟨0, fun _ _ h => h⟩, ?_⟩
  rintro ⟨g, hg⟩
  have h1 := congrFun (hg ![false, true]) 0
  have h2 := congrFun (hg ![false, true]) 1
  simp at h1 h2; rw [h1] at h2; exact absurd h2 (by decide)

/-- **4. Nothing at rest is this: any reading can be turned into any other.** -/
theorem nothing_at_rest_is_any_reading_into_any_other (H : Set ((S → Bool) → S → Bool)) (hH : Family H) :
    NothingAtRest H ↔ ∀ o o', ∃ f ∈ H, f o = o' := by
  classical
  constructor
  · intro h o o'
    have := h (fun x => decide (∃ f ∈ H, f o = x)) (fun f hf x => by
      apply decide_eq_decide.2
      constructor
      · rintro ⟨g, hg, hx⟩
        obtain ⟨k, hk, hb⟩ := hH.back f hf
        exact ⟨k ∘ g, hH.after k hk g hg, by simp [hx, hb]⟩
      · rintro ⟨g, hg, hx⟩
        exact ⟨f ∘ g, hH.after f hf g hg, by simp [hx]⟩) o o'
    have h1 : decide (∃ f ∈ H, f o = o) = true := decide_eq_true ⟨id, hH.nothing, rfl⟩
    rw [h1] at this
    exact of_decide_eq_true this.symm
  · intro h q hq o o'
    obtain ⟨f, hf, rfl⟩ := h o o'
    exact (hq f hf o).symm

variable [Fintype S]

/-- **5. Then nothing across two outputs stands.** If any reading can be turned into any other, a two-ended reading alike both ways that no hold
changes has nothing across two outputs. -/
theorem then_nothing_across_two_outputs_stands (H : Set ((S → Bool) → S → Bool)) (h : ∀ o o', ∃ f ∈ H, f o = o')
    (A : S → S → ℝ) (hs : ∀ p q, A p q = A q p) (hA : ∀ f ∈ H, ∀ o, twoEnded A (f o) = twoEnded A o) (p q : S) (hpq : p ≠ q) :
    A p q = 0 := by
  classical
  have same : ∀ o o', twoEnded A o = twoEnded A o' := fun o o' => by obtain ⟨f, hf, rfl⟩ := h o o'; exact (hA f hf o).symm
  let e : S → S → Bool := fun a r => decide (r = a)
  let d : S → S → ℝ := fun a r => if r = a then 1 else 0
  have s1 : ∀ a r, sg (e a r) = 1 - 2 * d a r := fun a r => by simp only [e, d, sg]; by_cases h : r = a <;> simp [h]; norm_num
  have s2 : ∀ r, sg (xor (e p r) (e q r)) = 1 - 2 * d p r - 2 * d q r := fun r => by
    simp only [e, d, sg]
    by_cases h1 : r = p
    · subst h1; simp [hpq]; norm_num
    · by_cases h2 : r = q
      · subst h2; simp [h1]; norm_num
      · simp [h1, h2]
  have key : twoEnded A (fun r => xor (e p r) (e q r)) - twoEnded A (e p) - twoEnded A (e q) + twoEnded A (fun _ => false) =
      ∑ a, ∑ b, A a b * (4 * (d p a * d q b) + 4 * (d q a * d p b)) := by
    unfold twoEnded
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [s2, s2, s1, s1, s1, s1, show sg false = 1 by simp [sg]]; ring
  rw [same _ (fun _ => false), same (e p) (fun _ => false), same (e q) (fun _ => false)] at key
  have val : ∑ a, ∑ b, A a b * (4 * (d p a * d q b) + 4 * (d q a * d p b)) = 4 * A p q + 4 * A q p := by
    simp only [d, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single p (fun a _ ha => by simp [ha]) (fun h' => absurd (Finset.mem_univ _) h'),
        Finset.sum_eq_single q (fun b _ hb => by simp [hb]) (fun h' => absurd (Finset.mem_univ _) h')]
      simp; ring
    · rw [Finset.sum_eq_single q (fun a _ ha => by simp [ha]) (fun h' => absurd (Finset.mem_univ _) h'),
        Finset.sum_eq_single p (fun b _ hb => by simp [hb]) (fun h' => absurd (Finset.mem_univ _) h')]
      simp; ring
  rw [val, ← hs p q] at key; linarith

/-- **6. One piece, from nothing at rest.** Let the holds be rearrangements. If nothing the context can make is at rest, neither in its readings
nor in which output is which, then a two-ended reading alike both ways that no hold changes is only a number. -/
theorem one_piece_from_nothing_at_rest [Nonempty S] (H : Set (Equiv.Perm S × (S → Bool)))
    (readings : ∀ o o', ∃ x ∈ H, turn x.1 x.2 o = o') (outputs : ∀ p q, ∃ x ∈ H, x.1 p = q) (A : S → S → ℝ) (hs : ∀ p q, A p q = A q p)
    (hA : ∀ x ∈ H, ∀ p q, A (x.1 p) (x.1 q) = sg (x.2 p) * sg (x.2 q) * A p q) : OnlyANumber A := by
  classical
  obtain ⟨p0⟩ := ‹Nonempty S›
  refine ⟨A p0 p0, fun p => ?_, fun p q hpq => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := outputs p0 p
    rw [hA x hx, sg_mul_self, one_mul]
  · refine then_nothing_across_two_outputs_stands {f | ∃ x ∈ H, f = turn x.1 x.2} (fun o o' => ?_) A hs ?_ p q hpq
    · obtain ⟨x, hx, h⟩ := readings o o'; exact ⟨_, ⟨x, hx, rfl⟩, h⟩
    · rintro _ ⟨x, hx, rfl⟩ o
      unfold twoEnded turn
      rw [← Equiv.sum_comp x.1 fun a => ∑ b, A a b * (sg (o a) * sg (o b))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Equiv.sum_comp x.1 fun b => A (x.1 a) b * (sg (o (x.1 a)) * sg (o b))]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hA x hx, sg_xor, sg_xor]; ring

end APFSib.FromTheDefinition
