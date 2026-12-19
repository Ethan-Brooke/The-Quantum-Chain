/-
APF Foundation Ledger — private research, Seeker 299
name: APFSeeker_a_complete_list_of_binary_readings_requires_eight_on_the_original_command_sector
title: A complete list of binary readings requires eight on the original command sector
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 10 v1.26, master f8615fb0, rows 1708, 1722, 1726–29, 3360–62, Sib 605, Auditor 219 and Seeker 298.
statement: Exact criterion and sharp width on the same command sector. The lower bound consumes row 1739 and the upper bound uses actual cell tests with the spent prefix.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_eight_actual_cell_tests_determine_all_later_paid_answers_on_the_served_slice

import Theorems.Thm_APFSeeker_the_paired_sign_tests_compare_the_two_command_domains_on_one_service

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

variable {C : NNReal} {n : Fin 4}

/-- Exact criterion on the served sector. The right side involves just the
    eight concrete gates, irrespective of the proposed representation. -/
theorem criterion {A : Type*} (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (h : ready n) (R : Room → A) :
    (∀ u v, R (room n u) = R (room n v) →
      Cells151.residual C (room n u) = Cells151.residual C (room n v)) ↔
    ∀ u v, R (room n u) = R (room n v) →
      ∀ i, (context89 (room n u).2 0).2 i = (context89 (room n v).2 0).2 i := by
  constructor
  · intro f u v e
    exact congrFun ((exactTests hc hr b h u v).1.mp (f u v e))
  · intro f u v e
    exact (exactTests hc hr b h u v).1.mpr (funext (f u v e))

/-- A family of k Boolean answers must have width at least eight.
    This is neither a charge nor a constraint on a circuit drawing. -/
theorem lower (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (k : ℕ) (R : Room → Fin k → Bool)
    (identifies : ∀ u v, R (room n u) = R (room n v) →
      Cells151.residual C (room n u) = Cells151.residual C (room n v)) :
    8 ≤ k := by
  let ask (t : Fin k → Bool) (v : Script) : Prop :=
    ∃ u, R (room n u) = t ∧ Cells151.residual C (room n u) ⟨gTwo,(commands v).append inspect⟩
  have bound : 132 ≤ Fintype.card (Fin k → Bool) := by
    apply (exactPaid C hc hr b n h).2 _ (fun u => R (room n u)) ask
    intro u v
    have q := contact hc hr b h u v (answer u v) rfl
    rw [q.2.2.2.1,← q.2.2.2.2.1]
    constructor
    · rintro ⟨t,eq,run⟩
      rw [← identifies t u eq]
      exact run
    · exact fun run => ⟨u,rfl,run⟩
  have small : 132 ≤ (2 : ℕ)^k := by simpa [Fintype.card_fun] using bound
  by_contra! bad
  have z : 132 ≤ (2 : ℕ)^7 :=
    le_trans small (Nat.pow_le_pow_right (by decide) (show k ≤ 7 by omega))
  exact (by decide : ¬132 ≤ (2 : ℕ)^7) z

theorem sharp (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n) :
    (∀ u v, (context89 (room n u).2 0).2 = (context89 (room n v).2 0).2 ↔
      Cells151.residual C (room n u) = Cells151.residual C (room n v)) ∧
    ∀ k (R : Room → Fin k → Bool), (∀ u v, R (room n u) = R (room n v) →
      Cells151.residual C (room n u) = Cells151.residual C (room n v)) → 8 ≤ k :=
  ⟨fun u v => (exactTests hc hr b h u v).1.symm,lower hc hr b h⟩

end Seeker.Timing299
