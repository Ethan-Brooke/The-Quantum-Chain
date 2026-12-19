/-
APF Foundation Ledger — private research, Seeker 299
name: APFSeeker_the_whole_B06_trial_reaches_the_cuts_and_admits_the_sign_test_at_three_keys
title: The whole B06 trial reaches the cuts and admits the sign test at three keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 10 v1.26, master f8615fb0, rows 1708, 1722, 1726–29, 3360–62, Sib 605, Auditor 219 and Seeker 298.
statement: Original service, full family and whole charge at each reached command cut. Every listed distinction agrees between the two cuts, and each actual offer is guarded.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheTwoVisibleSignsTheThirdContactAndTheWholePaidTrial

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

variable {C : NNReal} {hr : Respects C} {n : Fin 4}

/-- One choice of rotation before either launch. -/
theorem start (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ n, ready n ∧ ∀ b, HeldGrid138.OriginalRun C hr b 0 ∧
      Complete C hr b (startLeg 0 n.val) (reached 0 n.val home) := by
  obtain ⟨n,h⟩ := Profile186.named C hc hr 0
  exact ⟨n,(h false).2.2.2.1.1,fun b => ⟨(h b).1,(h b).2.2.1⟩⟩

theorem physical (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n) (u : Script) :
    let s := reached 0 n.val home
    let x := room n u
    Complete C hr b (prefixAt n u) x ∧
    (∀ i, value (x.2.1 i) = true) ∧
    context89 x.2 0 = circuit u ∧
    x.1 = s.1 ∧ x.2.1 = s.2.1 ∧ context89 x.2 1 = context89 s.2 1 :=
  Origin188.extend C hr b _ _ (Interface149.eight 0) u
    (Time185.beforeTests C hc hr b 0 n.val) (Time185.drawn 0 n.val) h

theorem compareCuts (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (u v : Script) :
    let x := room n u
    let y := room n v
    (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ context89 x.2 1 = context89 y.2 1) ∧
    SignInputs.listed x = SignInputs.listed y := by
  obtain ⟨_,a,_,g,l,r⟩ := physical hc hr b h u
  obtain ⟨_,d,_,k,m,t⟩ := physical hc hr b h v
  have eq := g.trans k.symm
  refine ⟨⟨eq,l.trans m.symm,r.trans t.symm⟩,?_⟩
  funext e
  obtain ⟨f,⟨i,rfl⟩|⟨i,rfl⟩⟩ := e
  · exact congrArg (APFPaper6.TiedGrid.readSide gTwo.1 i) eq
  · change APFMark.Inside.sideAt _ _ i (room n u).2 =
      APFMark.Inside.sideAt _ _ i (room n v).2
    simp only [APFMark.Inside.sideAt,a i,d i,Bool.true_or]

theorem contact (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (u v : Script) (e : Bool) (ok : answer u v = e) :
    offer C hr b n u v e := by
  obtain ⟨p,q,_,_,_,cost,ad,yes,r⟩ := Origin188.trial C hc hr b n h u v
  rw [← ok]
  exact ⟨p,q,cost,ad,r,yes⟩

end Seeker.Timing299
