/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-19; not gated, not reviewed)
name: APFSib_on_a_finite_list_every_K2_hold_has_a_reverse_on_the_listed_readings_that_is_itself_a_hold_a_run_of_the_hold_so_record_193s_reverse_clause_follows_from_the_others
title: On a finite list every K2 hold has a reverse on the listed readings that is itself a hold, a run of the hold;
 so record 193's reverse clause follows from the others
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-19 16:33 (see the definitions file). Record 193 (C1): a hold of a context
 rearranges the listed outputs of its held rings, each turned over or not; respects the common knock; keeps K1's
 table; keeps no record in any party of having been taken; has a reverse that is itself a hold; and is reached from
 doing nothing through holds. Record 233: a reversal is read on B01 physical states. K2's typed hold:
 APFPaper5.K2.IsHold (rearranges the listed family by a permutation of the list, each on one side or the other, and
 keeps the table).
status: theorems on the tree's typed K2 hold, for any states and any finite list.
statement: in words. A list of distinctions, finite; a table G; h a hold with permutation sigma and turns flip.
 1. (two_holds_one_after_the_other_are_a_hold, doing_nothing_is_a_hold) Holds compose, and doing nothing is a hold.
 2. (every_run_of_a_hold_is_a_hold)
 3. (a_hold_acts_on_the_listed_readings_by_its_signed_rearrangement, a_run_of_a_hold_acts_by_its_power)
 4. (every_hold_has_a_reverse_that_is_a_run_of_itself) There is m at least one such that m - 1 runs of h is a hold,
    and after h, or before it, gives back every listed reading.
 5. (what_composes_runs) Any further condition that doing nothing meets and that composition keeps, a run of a hold
    that meets it meets too. In particular a run of a step that commutes with the common knock commutes with it.
note: What it shows: with record 233 reading a reversal on the listed readings (the physical states of that profile;
 on held rings the listed outputs fix the state), record 193's "has a reverse that is itself a hold" follows from
 its clauses on rearranging and keeping the table, wherever its other clauses (the common knock, no record, reached
 from doing nothing) are kept by composition, as 5 gives for the common knock. What it does not show: that "keeps
 no record" composes in the counted B06 sense (the tree's keptByFragments_append and keepsNoRecord_append_fragmentwise
 are the place to look), or that the count changes: a clause of record 193 is its own atom only at Sib 543's
 clause grain, and taking it out is the author's word. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFSib_TheListedReadingsOfAStateTheSignedRearrangementTheyUndergoAndTheProfilesOfK2sStatesAndScores
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Perm

set_option autoImplicit false

namespace APFSib.CarrierShadow

open APFPaper5.K2

universe uI uX uD

variable {ι : Type uI} {X : Type uX} {D : Type uD}

/-- 1. Two holds one after the other are a hold. -/
theorem two_holds_one_after_the_other_are_a_hold (reads : D → X → Bool) (dist : ι → D) (G : ι → ι → ℝ)
    (h1 h2 : X → X) (s1 s2 : Equiv.Perm ι) (f1 f2 : ι → Bool)
    (H1 : IsHold reads dist G h1 s1 f1) (H2 : IsHold reads dist G h2 s2 f2) :
    IsHold reads dist G (h1 ∘ h2) (s1.trans s2) (fun i => xor (f1 i) (f2 (s1 i))) := by
  refine ⟨fun i x => ?_, fun a b => ?_⟩
  · simp only [Function.comp_apply, Equiv.coe_trans]
    rw [H1.1 i, H2.1 (s1 i) x, Bool.xor_assoc]
  · simp only [Equiv.coe_trans, Function.comp_apply]
    rw [H2.2, H1.2]

/-- 1. Doing nothing is a hold. -/
theorem doing_nothing_is_a_hold (reads : D → X → Bool) (dist : ι → D) (G : ι → ι → ℝ) :
    IsHold reads dist G id (Equiv.refl ι) (fun _ => false) :=
  ⟨fun _ _ => by simp, fun _ _ => rfl⟩

/-- 2. Every run of a hold is a hold. -/
theorem every_run_of_a_hold_is_a_hold (reads : D → X → Bool) (dist : ι → D) (G : ι → ι → ℝ)
    (h : X → X) (s : Equiv.Perm ι) (f : ι → Bool) (H : IsHold reads dist G h s f) (k : ℕ) :
    ∃ (s' : Equiv.Perm ι) (f' : ι → Bool), IsHold reads dist G (h^[k]) s' f' := by
  induction k with
  | zero => exact ⟨_, _, doing_nothing_is_a_hold reads dist G⟩
  | succ k ih =>
    obtain ⟨s', f', H'⟩ := ih
    rw [Function.iterate_succ]
    exact ⟨_, _, two_holds_one_after_the_other_are_a_hold reads dist G _ _ _ _ _ _ H' H⟩

/-- 3. A hold acts on the listed readings by its signed rearrangement. -/
theorem a_hold_acts_on_the_listed_readings_by_its_signed_rearrangement (reads : D → X → Bool) (dist : ι → D)
    (G : ι → ι → ℝ) (h : X → X) (s : Equiv.Perm ι) (f : ι → Bool) (H : IsHold reads dist G h s f) (x : X) :
    listedReadings reads dist (h x) = signedRearrangement s f (listedReadings reads dist x) := by
  funext i
  exact H.1 i x

/-- 3. A run of a hold acts by the power. -/
theorem a_run_of_a_hold_acts_by_its_power (reads : D → X → Bool) (dist : ι → D)
    (G : ι → ι → ℝ) (h : X → X) (s : Equiv.Perm ι) (f : ι → Bool) (H : IsHold reads dist G h s f) (k : ℕ) (x : X) :
    listedReadings reads dist (h^[k] x) = (signedRearrangement s f ^ k) (listedReadings reads dist x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', a_hold_acts_on_the_listed_readings_by_its_signed_rearrangement reads dist G h s f H,
      ih, pow_succ', Equiv.Perm.mul_apply]

/-- 4. On a finite list, every hold has a reverse that is a run of itself. -/
theorem every_hold_has_a_reverse_that_is_a_run_of_itself [Fintype ι] [DecidableEq ι] (reads : D → X → Bool)
    (dist : ι → D) (G : ι → ι → ℝ) (h : X → X) (s : Equiv.Perm ι) (f : ι → Bool) (H : IsHold reads dist G h s f) :
    ∃ m : ℕ, 1 ≤ m ∧ (∃ (s' : Equiv.Perm ι) (f' : ι → Bool), IsHold reads dist G (h^[m - 1]) s' f') ∧
      ∀ x : X, listedReadings reads dist (h^[m - 1] (h x)) = listedReadings reads dist x ∧
        listedReadings reads dist (h (h^[m - 1] x)) = listedReadings reads dist x := by
  set A := signedRearrangement s f
  have hpos : 0 < orderOf A := orderOf_pos A
  refine ⟨orderOf A, hpos, every_run_of_a_hold_is_a_hold reads dist G h s f H _, fun x => ⟨?_, ?_⟩⟩
  · rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos,
      a_run_of_a_hold_acts_by_its_power reads dist G h s f H, pow_orderOf_eq_one, Equiv.Perm.one_apply]
  · rw [← Function.iterate_succ_apply' h, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos,
      a_run_of_a_hold_acts_by_its_power reads dist G h s f H, pow_orderOf_eq_one, Equiv.Perm.one_apply]

/-- 5. What doing nothing meets and composition keeps, a run of a step that meets it meets too. -/
theorem what_composes_runs (P : (X → X) → Prop) (hid : P id) (hcomp : ∀ a b, P a → P b → P (a ∘ b))
    (h : X → X) (hh : P h) (k : ℕ) : P (h^[k]) := by
  induction k with
  | zero => exact hid
  | succ k ih => rw [Function.iterate_succ]; exact hcomp _ _ ih hh

/-- 5. In particular a run of a step that commutes with the common knock commutes with it. -/
theorem a_run_of_a_step_that_commutes_with_the_knock_commutes_with_it (h c : X → X)
    (hc : ∀ x, h (c x) = c (h x)) (k : ℕ) (x : X) : h^[k] (c x) = c (h^[k] x) :=
  Function.Commute.iterate_left (fun y => hc y) k x

end APFSib.CarrierShadow
