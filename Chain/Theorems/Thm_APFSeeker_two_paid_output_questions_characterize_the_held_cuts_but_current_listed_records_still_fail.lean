/-
APF Foundation Ledger — private research, Seeker 299
name: APFSeeker_two_paid_output_questions_characterize_the_held_cuts_but_current_listed_records_still_fail
title: Two paid output questions characterize the held cuts but current listed records still fail
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 10 v1.26, master f8615fb0, rows 1708, 1722, 1726–29, 3360–62, Sib 605, Auditor 219 and Seeker 298.
statement: Two authorized first-ring questions suffice between held cuts. Their answers are operational. The original list still fails even on held inputs. The free last update starts before settling.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_served_trial_has_one_list_of_distinctions_and_two_paid_futures

import Theorems.Thm_APFOccupant_a_held_rings_own_distinctions_are_two_its_four_held_states_are_told_apart_by_marks_3_and_7_and_by_no_one_mark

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

open APFPaper5.K1.SideAndRing (held)

variable {C : NNReal} {n : Fin 4}

/-- At held cuts, two specific offers of original, priced words suffice.
    The two sides of each equivalence use their own original prefixes. -/
theorem heldIff (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (u v : Script)
    (hu : held (context89 (room n u).2 0)) (hv : held (context89 (room n v).2 0)) :
    let probe := fun (i : Fin 8) => Cells151.readCell (.inr (Timed150.j 0 i))
    Cells151.residual C (room n u) = Cells151.residual C (room n v) ↔
      ∀ i : Fin 8, i = 3 ∨ i = 7 →
        (InClass C gTwo (launch b) ⟨gTwo,(prefixAt n u).append (probe i)⟩ ↔
         InClass C gTwo (launch b) ⟨gTwo,(prefixAt n v).append (probe i)⟩) := by
  dsimp only
  rw [(exactTests hc hr b h u v).1]
  constructor
  · intro e i _
    exact (paidGate hc hr b h u i).2.1.trans
      ((by rw [e] : (context89 (room n u).2 0).2 i = true ↔
                    (context89 (room n v).2 0).2 i = true).trans
        (paidGate hc hr b h v i).2.1.symm)
  · intro e
    have same (i : Fin 8) (hi : i = 3 ∨ i = 7) :
        (context89 (room n u).2 0).2 i = (context89 (room n v).2 0).2 i :=
      Bool.eq_iff_iff.mpr ((paidGate hc hr b h u i).2.1.symm.trans
        ((e i hi).trans (paidGate hc hr b h v i).2.1))
    exact congrArg Prod.snd
      (APFOccupant.HeldRing.marks_3_and_7_tell_held_states_apart _ _ hu hv
        (same 3 (.inl rfl)) (same 7 (.inr rfl)))

/-- The free step starts outside the held subset. Its last cut is held. -/
theorem moving (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n) :
    ¬ held (context89 (room n (returning 3)).2 0) ∧
    held (context89 (room n (returning 4)).2 0) := by
  rw [(physical hc hr b h (returning 3)).2.2.1,(physical hc hr b h (returning 4)).2.2.1,
    codes.2.1,codes.2.2.1]
  exact ⟨fun e => (by decide : eightStep (ofCode 150).1 (ofCode 150).2 1 ≠
    (ofCode 150).2 1) (congrFun e 1),funext (by decide +kernel)⟩

/-- At two held states the listed original readings still agree, though a
    direct question on the first sign distinguishes the completed states. -/
theorem heldControl (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n) :
    let x := room n []
    let y := room n (returning 4)
    held (context89 x.2 0) ∧ held (context89 y.2 0) ∧
    SignInputs.listed x = SignInputs.listed y ∧
    offer C hr b n [] [] true ∧ offer C hr b n (returning 4) [] false ∧
    Cells151.residual C x ≠ Cells151.residual C y := by
  have p := contact hc hr b h [] [] true (by decide +kernel)
  have q := contact hc hr b h (returning 4) [] false (by decide +kernel)
  refine ⟨?_,(moving hc hr b h).2,(compareCuts hc hr b h [] (returning 4)).2,p,q,?_⟩
  · rw [(physical hc hr b h []).2.2.1]
    exact funext (by decide +kernel)
  · intro same
    have ok := p.2.2.2.2.1.mpr rfl
    rw [same] at ok
    exact Bool.false_ne_true (q.2.2.2.2.1.mp ok)

end Seeker.Timing299
