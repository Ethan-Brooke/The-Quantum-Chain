/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_repeated_original_coupled_knocks_execute_and_use_only_existing_keys
title: Repeated native coupled knocks execute using the original keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on whole-word execution and cost. The original two-cell keeper and Sib's original re-entry proof, atom pass 5.
status: Scoped original-world result.
statement: Every such word sends its starting room to the iterated action. Its empty and positive charges are explicit and use only the original keys.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_OriginalCoupledKnockWord

set_option autoImplicit false
open APFPaper1.Continuation APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge)
open APFOne.TicksBeforePair (site)

namespace Seeker.Knock370

theorem run (n : ℕ) (x : St gTwo) :
    Executes step (word n) x ((act knock)^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ⟨act knock x,⟨trivial,rfl⟩,ih (act knock x)⟩

theorem priceZero : charge (word 0) = ∅ := rfl

theorem priceSucc (n : ℕ) : charge (word (n+1)) = keptFrag gTwo gTwo gTwo knock := by
  induction n with
  | zero => exact Finset.union_empty _
  | succ n ih =>
    change keptFrag gTwo gTwo gTwo knock ∪ charge (word (n+1)) = _
    rw [ih,Finset.union_idempotent]

theorem keys (n : ℕ) : charge (word n) ⊆ Seeker.Dispatch.keys := by
  cases n with
  | zero => rw [priceZero]; exact Finset.empty_subset _
  | succ n =>
    rw [priceSucc]
    have h := bill_at_every_phase 1 site
    change keptFrag gTwo gTwo gTwo knock ∪ resource gTwo ⟨gTwo,writeServe site⟩ =
      resource gTwo (pKeepTwo site).val at h
    change _ ⊆ resource gTwo (pKeepTwo site).val
    rw [← h]
    exact Finset.subset_union_left

end Seeker.Knock370
