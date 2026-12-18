/-
APF Foundation Ledger — private research, Seeker 280
name: APFSeeker_TheTwoReturnsOnTheOriginalPaidOrderTrial
title: The original order trial comparing a literal return with a return of the complete paid profile
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 279 and the original joined world, wires, held pair and clock laps on master 26b12017.
statement: The original order trial comparing a literal return with a return of the complete paid profile. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_wire_returns_both_rings_to_the_prepared_reading_and_keeps_no_address_on_any_input
import Definitions.Def_APFPaper5_K2_HoldWord

set_option autoImplicit false

namespace Seeker.Raw280

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

open APFPaper5.K2 (IsAdmittedReverse)

/-- Compare histories at a common aligned cut, with the original prefix. -/
def Both (C : NNReal) (hr : Respects C) (b : Bool) (w : LocalWord) (s : Room) (n : ℕ) : Prop :=
  let z := room101 n s
  let x := leftEnd s n
  let y := rightEnd s n
  let u := leftWord w n
  let v := rightWord w n
  Distinction C hr b u v x y ∧ residual C x ≠ residual C y ∧
  served C hr b (w.append (laps101 n)) z (0,0) ∧ z.2 = s.2 ∧
  served C hr b (u.append resetWord) z (0,0) ∧
  served C hr b (v.append resetWord) z (0,0) ∧
  (folded x).2 ≠ (folded y).2 ∧
  served C hr b (u.append foldWord) (folded x) (0,0) ∧
  served C hr b (v.append foldWord) (folded y) (0,0) ∧
  joined C hr b (u.append foldWord) (v.append foldWord) (folded x) (folded y) ∧
  joined C hr b (u.append foldWord) (w.append (laps101 n)) (folded x) z ∧
  joined C hr b (v.append foldWord) (w.append (laps101 n)) (folded y) z ∧
  Complete C hr b (offer (u.append foldWord)) (folded x) ∧
  Complete C hr b (offer (v.append foldWord)) (folded y) ∧
  ∀ q : LocalWord, ¬IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
    (fun g p k => k ∈ resource g p) step foldWord q

end Seeker.Raw280
