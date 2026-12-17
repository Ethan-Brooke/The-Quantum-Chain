/-
APF Foundation Ledger — private research, Seeker 226
name: APFSeeker_an_unvisited_link_does_not_change_any_paid_future_of_the_served_receiver
title: Every future under the served prefix has the same admission answer on the tube and the specified echo change
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, Sib 559, TrialField140, Trial142, Seeker 225.
statement: Every future under the served prefix has the same admission answer on the tube and the specified echo change. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_no_other_fragment_moves_an_entry_out_of_its_first_way_parity

set_option autoImplicit false

namespace Seeker.Link226

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open APFOne.TubeForm (tubeFormLinks)
open APFSib.Undoing (nudgedTube)
open Seeker.TrialField140 (liftRoom setFirst)
open Seeker.Trial142 (served reached context flight)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (keys)
open Seeker.Price086 (bill86)
open APFPaper6.TwoWaysGrid (JField zeroJ)

theorem commonFuture {g j : Ctx} (w : Word Fr g j) (x : StQ g) (R : LinksQ)
    (h : safe x) (e : agrees x.1.2.1 R) :
    (∃ y, Executes stepQO w (setFirst R x) y) ↔ ∃ z, Executes stepQO w x z := by
  induction w with
  | nil => exact iff_of_true ⟨_,rfl⟩ ⟨_,rfl⟩
  | @cons a b c f w ih =>
    have same : runsQO f (setFirst R x) ↔ runsQO f x := by cases f <;> rfl
    have act := sameStep f x R h e
    have eq : (actQO f x).1.2.1 = x.1.2.1 := by
      cases f with
      | grid _ op => cases op <;> rfl
      | _ => rfl
    have next := ih (actQO f x) (keepStep f x h) (eq.symm ▸ e)
    rw [← act] at next
    constructor
    · rintro ⟨y,_,⟨guarded,rfl⟩,rest⟩
      obtain ⟨u,run⟩ := next.mp ⟨y,rest⟩
      exact ⟨u,_,⟨same.mp guarded,rfl⟩,run⟩
    · rintro ⟨y,_,⟨guarded,rfl⟩,rest⟩
      obtain ⟨u,run⟩ := next.mpr ⟨y,rest⟩
      exact ⟨u,_,⟨same.mpr guarded,rfl⟩,run⟩

end Seeker.Link226
