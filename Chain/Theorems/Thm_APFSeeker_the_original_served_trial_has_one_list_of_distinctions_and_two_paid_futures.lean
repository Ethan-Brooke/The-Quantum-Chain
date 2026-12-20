/-
APF Foundation Ledger — private research, Seeker 299
name: APFSeeker_the_original_served_trial_has_one_list_of_distinctions_and_two_paid_futures
title: The original served trial has one list of distinctions and two paid futures
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 10 v1.26, master f8615fb0, rows 1708, 1722, 1726–29, 3360–62, Sib 605, Auditor 219 and Seeker 298.
statement: One common preparation for both original launch bits. Before the final empty update the two-command futures agree but an additional interaction separates. After waiting even the full native profiles agree. Eight Boolean values suffice and are necessary here.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_last_empty_update_changes_a_paid_answer_while_preserving_every_invariant_reading
import Theorems.Thm_APFSeeker_a_complete_list_of_binary_readings_requires_eight_on_the_original_command_sector

set_option autoImplicit false

namespace Seeker.Timing299

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Domain089 (context89)
open Seeker.Prepare150 (reached atPhase)
open Seeker.Time185 (startLeg)
open Seeker.Origin188
open APFOne.ReturnTest APFOne.TurnWriter
open APFSib.E4Ring (ofCode rawMarks37)
open APFSib.Predictor (SameFuture)

/-- A physically priced counterexample to completeness of present
    distinctions, with the positive characterization on the same sector. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ n : Fin 4, ready n ∧ ∀ b : Bool,
      HeldGrid138.OriginalRun C hr b 0 ∧
      Complete C hr b (startLeg 0 n.val) (reached 0 n.val home) ∧
      (∀ u : Script, Complete C hr b (prefixAt n u) (room n u) ∧
        context89 (room n u).2 0 = circuit u) ∧
      (∀ k, charge (commands (intervene k)) = ∅) ∧
      separates C hr b n (returning 4) (returning 2) (intervene 3) ∧
      separates C hr b n (returning 4) (returning 3) (intervene 3) ∧
      closed C hr b n (returning 4 ++ [0]) (returning 3 ++ [0]) ∧
      closed C hr b n (returning 4 ++ [0,0]) (returning 2 ++ [0,0]) ∧
      (∀ k : Fin 7, rawMarks37 (context89 (room n (early.take k.val)).2 0) =
        rawMarks37 (context89 (room n (late.take k.val)).2 0)) ∧
      separates C hr b n early late (intervene 2) ∧
      closed C hr b n (early ++ [0]) (late ++ [0]) ∧
      ¬ listedSuffice C n ∧
      (∀ u v, (context89 (room n u).2 0).2 = (context89 (room n v).2 0).2 ↔
        Cells151.residual C (room n u) = Cells151.residual C (room n v)) ∧
      ∀ k (R : Room → Fin k → Bool), (∀ u v, R (room n u) = R (room n v) →
        Cells151.residual C (room n u) = Cells151.residual C (room n v)) → 8 ≤ k := by
  obtain ⟨n,h,initial⟩ := start C hc hr
  refine ⟨n,h,?_⟩
  intro b
  obtain ⟨a,p⟩ := initial b
  obtain ⟨x,y,j,k⟩ := timing hc hr b h
  obtain ⟨_,_,_,f,g,l⟩ := equalLog hc hr b h
  exact ⟨a,p,fun u => ⟨(physical hc hr b h u).1,(physical hc hr b h u).2.2.1⟩,
    emptyContact,x,y,j,k,fun i => (f i).2.2.1,g,l,currentFails hc hr b h,
    sharp hc hr b h⟩

end Seeker.Timing299
