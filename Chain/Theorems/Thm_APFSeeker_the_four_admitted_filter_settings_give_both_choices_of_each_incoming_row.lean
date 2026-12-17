/-
APF Foundation Ledger — private research, Seeker 201
name: APFSeeker_the_four_admitted_filter_settings_give_both_choices_of_each_incoming_row
title: Each entire outgoing row and each forwarded contribution depends on just its own binary setting
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 138, the original grid, opposed-pair writer and native clock.
statement: Each entire outgoing row and each forwarded contribution depends on just its own binary setting. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_FourSingleWayMakesDuringTheSameNineTicksAndTheClosingLap
import Theorems.Thm_APFSeeker_the_unequal_turns_on_the_two_rows_relate_the_two_received_values_at_the_diagonal

set_option autoImplicit false

namespace Seeker.Flanks201

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (gainPair madePairF)
open Seeker.Clock200

theorem values (a b : Bool) :
    offered a b hub site = low a ∧ offered a b hub north = high b := by
  cases a <;> cases b <;> decide +kernel

theorem halves (a b : Bool) :
    fromO (offered a b) = ((0,-weight a),(0,0)) ∧
    fromN (offered a b) = ((weight b,0),(0,0)) := by
  unfold fromO fromN
  rw [(values a b).1,(values a b).2]
  simp [low,high,partO,partN]

theorem joins (a b : Bool) :
    (joined a b).1.2 hub middle = (⟨0,-weight a,weight b,0⟩,⟨0,0,0,0⟩) := by
  change (APFSib.Links.trueFrom (MarkWorld.relay (offered a b hub site).1)
      (MarkWorld.relay (offered a b hub north).1),
    APFSib.Links.trueFrom (MarkWorld.relay (offered a b hub site).2)
      (MarkWorld.relay (offered a b hub north).2)) = _
  rw [(values a b).1,(values a b).2]
  simp [APFSib.Links.trueFrom,MarkWorld.relay,low,high]

theorem separate (a b c d : Bool) :
    (offered a b hub site = offered c d hub site ↔ a = c) ∧
    (offered a b hub north = offered c d hub north ↔ b = d) ∧
    (fromO (offered a b) = fromO (offered c d) ↔ a = c) ∧
    (fromN (offered a b) = fromN (offered c d) ↔ b = d) ∧
    ((joined a b).1.2 hub middle = (joined c d).1.2 hub middle ↔ a = c ∧ b = d) := by
  rw [(values a b).1,(values a b).2,(values c d).1,(values c d).2,
      (halves a b).1,(halves a b).2,(halves c d).1,(halves c d).2,joins,joins]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem breaksTie (a b : Bool) : linked (offered a b) ↔ a = b := by
  unfold linked
  rw [(values a b).1,(values a b).2]
  cases a <;> cases b <;> decide

end Seeker.Flanks201
