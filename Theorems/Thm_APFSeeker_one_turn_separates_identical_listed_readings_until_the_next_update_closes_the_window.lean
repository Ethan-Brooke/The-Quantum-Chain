/-
APF Foundation Ledger — private research, Seeker 299
name: APFSeeker_one_turn_separates_identical_listed_readings_until_the_next_update_closes_the_window
title: One turn separates identical listed readings until the next update closes the window
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 10 v1.26, master f8615fb0, rows 1708, 1722, 1726–29, 3360–62, Sib 605, Auditor 219 and Seeker 298.
statement: Two windows with a common intervention. After delay every native continuation agrees with the full spent prefix. On the equal-length pair all seven cut readings are matched.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_updates_before_rest_and_a_matched_log_are_hidden_from_both_signs
import Theorems.Thm_APFSeeker_the_eight_actual_cell_tests_determine_all_later_paid_answers_on_the_served_slice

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

theorem separate (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (u v w : Script)
    (e : SameFuture APFSib.E4Ring.move rawMarks37 (circuit u) (circuit v))
    (yes : answer u w = true) (no : answer v w = false) :
    separates C hr b n u v w := by
  have p := contact hc hr b h u w true yes
  have q := contact hc hr b h v w false no
  have neq : Cells151.residual C (room n u) ≠ Cells151.residual C (room n v) := by
    intro same
    have ok := p.2.2.2.2.1.mpr rfl
    rw [same] at ok
    exact Bool.false_ne_true (q.2.2.2.2.1.mp ok)
  have data := compareCuts hc hr b h u v
  refine ⟨?_,data.1,data.2,p,q,fun eq => neq (withSpent eq),neq⟩
  rw [(physical hc hr b h u).2.2.1,(physical hc hr b h v).2.2.1]
  exact e

theorem delay (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (u v : Script) (e : circuit u = circuit v) : closed C hr b n u v := by
  apply finish hc hr b h
  rw [(physical hc hr b h u).2.2.1,(physical hc hr b h v).2.2.1,e]

/-- The very same contact can still recover the distinction one low
    command later. Two lows leave no subsequent native separator. -/
theorem timing (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n) :
    separates C hr b n (returning 4) (returning 2) (intervene 3) ∧
    separates C hr b n (returning 4) (returning 3) (intervene 3) ∧
    closed C hr b n (returning 4 ++ [0]) (returning 3 ++ [0]) ∧
    closed C hr b n (returning 4 ++ [0,0]) (returning 2 ++ [0,0]) := by
  obtain ⟨e,f,g,_,_,_,_,p,q,r,s⟩ := codes
  obtain ⟨l,m,a,_,_⟩ := answers
  refine ⟨separate hc hr b h _ _ _ ?_ a l,separate hc hr b h _ _ _ ?_ a m,
    delay hc hr b h _ _ (r.trans q.symm),delay hc hr b h _ _ (s.trans p.symm)⟩
  · rw [g,e]
    exact fun w => (blind.1 w).symm
  · rw [g,f]
    exact fun w => (blind.2.1 w).symm

theorem equalLog (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n) :
    early.length = late.length ∧ early ≠ late ∧
    (∀ c : Fin 3, early.count c = late.count c) ∧
    (∀ k : Fin 7, let x := room n (early.take k.val)
                  let y := room n (late.take k.val)
                  Complete C hr b (prefixAt n (early.take k.val)) x ∧
                  Complete C hr b (prefixAt n (late.take k.val)) y ∧
                  rawMarks37 (context89 x.2 0) = rawMarks37 (context89 y.2 0) ∧
                  SignInputs.listed x = SignInputs.listed y) ∧
    separates C hr b n early late (intervene 2) ∧
    closed C hr b n (early ++ [0]) (late ++ [0]) := by
  obtain ⟨_,_,_,p,q,r,s,_,_,_,_⟩ := codes
  obtain ⟨_,_,_,a,d⟩ := answers
  obtain ⟨length,ne,counts,log⟩ := matching
  refine ⟨length,ne,counts,?_,separate hc hr b h _ _ _ ?_ a d,
    delay hc hr b h _ _ (r.trans s.symm)⟩
  · intro k
    have x := physical hc hr b h (early.take k.val)
    have y := physical hc hr b h (late.take k.val)
    refine ⟨x.1,y.1,?_,(compareCuts hc hr b h _ _).2⟩
    rw [x.2.2.1,y.2.2.1]
    exact log k
  · rw [p,q]
    exact blind.2.2

end Seeker.Timing299
