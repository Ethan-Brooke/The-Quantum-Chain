/-
APF Foundation Ledger — private research, Seeker 286
name: APFSeeker_the_original_trial_can_pass_the_first_answer_to_the_partner_or_complete_without_saving_it
title: The original B06 service admits both histories with the full task and the same three keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 284 and 285 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: The original B06 service admits both histories with the full task and the same three keys. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_all_four_partner_phases_are_already_reachable_so_no_fifth_held_answer_can_be_reserved

set_option autoImplicit false

namespace Seeker.Raw286

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight input)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFOccupant.RingWordsSpread (RMove)
open APFOccupant.RingWords (knockAtCtx permCtx)
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord)
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open APFSib.MobiusOccupant.OwnSteps (ownStep ownStepCtx)
open Seeker.Split150 (tick)
open Seeker.Setting282 (common)
open Seeker.Orient283
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)
open Seeker.Response284

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room}
variable {r q : Stage} {p : Fin 4}

theorem before {v : LocalWord} {z : Room} {i : Fin 4}
    (a : atCut C hr b w s earlyStage (held p)) (d : atCut C hr b v z (held 2) (held i)) :
    Complete C hr b (w.append readSecond) s ∧
    ¬InClass C gTwo (launch b) ⟨gTwo,v.append readSecond⟩ ∧ residual C s ≠ residual C z := by
  let key := Sum.inr (α := Fin 2) (Timed150.j 0 1)
  have x := Cells151.completeRead C hr b w s a.1 key
  have y := Cells151.completeRead C hr b v z d.1 key
  have high : Cells151.bit s key = true :=
    (Timed150.rawGate 0 1 s).trans (congrFun (congrArg Prod.snd a.2.2.1) 1)
  have low : Cells151.bit z key = false :=
    (Timed150.rawGate 0 1 z).trans (congrFun (congrArg Prod.snd d.2.2.1) 1)
  have no : ¬InClass C gTwo (launch b) ⟨gTwo,v.append (readCell key)⟩ :=
    fun e => Bool.false_ne_true (low.symm.trans (y.1.mp e))
  refine ⟨x.2.1 high,no,?_⟩
  intro eq
  have m := Cells151.fromPrefix C _ _ _ a.1.1 a.1.2.2.2.1
  have n := Cells151.fromPrefix C _ _ _ d.1.1 d.1.2.2.2.1
  exact no ((iff_of_eq (congrFun (m.trans (eq.trans n.symm)) ⟨gTwo,readCell key⟩)).mp
    (x.2.1 high).2.1)

theorem fork (h : served C hr b w s (1,1)) :
    let x := begun s
    let y := after 0 s
    let l := earlier w
    let m := later w
    atCut C hr b l x earlyStage (held 1) ∧ served C hr b m y (2,1) ∧
    residual C x ≠ residual C y ∧ rest x = y ∧
    joined C hr b (l.append (program waitThree)) (m.append (program waitThree))
      (rest x) (rest y) ∧
    APFMark.Inside.firstOf (saved x).2 = APFMark.Inside.firstOf y.2 ∧
    served C hr b (l.append remember) (saved x) (2,2) ∧
    served C hr b (m.append remember) (saved y) (2,1) ∧
    served C hr b ((l.append remember).append witnessRead) (saved x) (2,2) ∧
    ¬InClass C gTwo (launch b) ⟨gTwo,(m.append remember).append witnessRead⟩ ∧
    charge ((m.append remember).append witnessRead) = keys ∧
    residual C (saved x) ≠ residual C (saved y) := by
  have a := openRun h
  have d := lateRun h
  have u := onEarly h
  have j := ordinary a d (Eq.refl s.1)
  obtain ⟨yes,no,c⟩ := reading h
  exact ⟨a,asHeld d,(before a d).2.2,exactReturn s,j.2.2.1,u.2,u.1,onLate h,
    yes,no,c,(lasting h []).2.2⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (n : ℕ) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    let w := (((startLeg 0 0).append resetWord).append (laps101 n)).append both
    let s := next (room101 n (source home))
    served C hr b w s (1,1) ∧
    joined C hr b ((earlier w).append (program waitThree)) ((later w).append (program waitThree))
      (rest (begun s)) (rest (after 0 s)) ∧
    served C hr b (((earlier w).append remember).append witnessRead) (saved (begun s)) (2,2) ∧
    served C hr b ((later w).append remember) (saved (after 0 s)) (2,1) ∧
    residual C (saved (begun s)) ≠ residual C (saved (after 0 s)) := by
  obtain ⟨o,h,_⟩ := Response284.named C hc hr b n
  obtain ⟨_,_,_,_,e,_,_,a,u,_,_,k⟩ := fork h
  exact ⟨o,h,e,u,a,k⟩

end Seeker.Raw286
