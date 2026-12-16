/-
APF Foundation Ledger — private research, Seeker 198
name: APFSeeker_the_original_trial_distinguishes_the_price_the_profile_and_the_optional_openings
title: The receiver can test both openings and restore the held phases at the original bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 501, Seeker 197, the native B06 kept fragment, E4 wires and typed execution.
statement: The receiver can test both openings and restore the held phases at the original bill. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_feedback_lap_and_its_bypass_each_reuse_original_mark_addresses
import Theorems.Thm_APFSeeker_the_original_drive_forms_retain_both_openings_as_syntax
import Theorems.Thm_APFSeeker_the_openings_can_be_read_and_the_held_pair_restored_at_the_whole_original_bill
import Theorems.Thm_APFSeeker_two_original_preparations_merge_in_paid_profile_while_their_drive_forms_differ

set_option autoImplicit false

namespace Seeker.Kept198

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFMark.Inside (twoModulators signZ Wire runWire drawCell)
open APFPaper6.TurnRule3 (Num4 weight)
open APFPaper6.MarkWorld (relay SideOpen partOn)
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89)
open Seeker.Interface149 (input eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Frame194 (Pair paired reading served vector)
open Seeker.Relay196 (bank members present reopened recoverWire)
open APFSib.Undoing (famSum)
open APFOne.RelativeRead (eqE)
open Seeker.Split150 (tick)

open Seeker.Drive197
open Seeker.Relay196 (send tap storeWord recoverWord)
open Seeker.Cells151 (residual readCell bit)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem paidScan (h : served C hr b w s a) (p : Bool × Bool) (m : Form)
    (hm : s.2.1 0 = m) :
    let x := bank s
    let v := (w.append present).append (word showWire)
    let u := v.append (Trace150.scan 0 (fun i => if i = 2 then p.1 else p.2) m [2,6])
    (InClass C gTwo (launch b) ⟨gTwo,u⟩ ↔ openings x = p) ∧
    (openings x = p → Complete C hr b u (displayed x) ∧
      served C hr b (u.append (word repair)) (repaired x) (cycle a)) := by
  have listed : (displayed (bank s)).2.1 0 = m := by
    rw [listedEq]
    change (after 1 s).2.1 0 = m
    rw [Prepare150.ownAfter]
    exact hm
  have sc := scanBoth (showPaid h).1 p m listed
  refine ⟨sc.1.trans (by rw [flags]),?_⟩
  intro e
  have d := sc.2 ((flags (bank s)).trans e)
  exact ⟨d, restorePaid h d⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ a : Pair, ∃ p : Bool × Bool, ∀ b : Bool,
      let w := startLeg 0 0
      let v := (w.append present).append (word showWire)
      let u := v.append (Trace150.scan 0 (fun i => if i = 2 then p.1 else p.2) scratch [2,6])
      HeldGrid138.OriginalRun C hr b 1 ∧ served C hr b w home a ∧
      served C hr b (w.append lap) (endRoom home) (cycle a) ∧
      served C hr b (w.append bypass) (bypassRoom home) (a.1,a.2+1) ∧
      (∀ ε : NNReal, Price086.bill86 ε lap = 2 * ε ∧ Price086.bill86 ε bypass = ε) ∧
      terms (endRoom home) = p ∧ both (displayed (bank home)) = p ∧
      reading (displayed (bank home)) = reading (endRoom home) ∧
      Complete C hr b v (displayed (bank home)) ∧
      Complete C hr b u (displayed (bank home)) ∧
      served C hr b (u.append (word repair)) (repaired (bank home)) (cycle a) := by
  obtain ⟨a,ready⟩ := Frame194.originalPair C hc hr
  refine ⟨a,openings (bank home),?_⟩
  intro b
  have h := (ready b).2
  have hm : home.2.1 0 = scratch := namedScratch 0 0
  have test := (paidScan h (openings (bank home)) scratch hm).2 rfl
  exact ⟨(HeldGrid138.named C hc hr b 1).1,h,law h,bypassServes h,prices,earlier home,
    flags _,ordinary _,(showPaid h).1,test.1,test.2⟩

end Seeker.Kept198
