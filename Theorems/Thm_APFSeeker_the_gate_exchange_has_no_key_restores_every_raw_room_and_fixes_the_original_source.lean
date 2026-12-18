/-
APF Foundation Ledger — private research, Seeker 283
name: APFSeeker_the_gate_exchange_has_no_key_restores_every_raw_room_and_fixes_the_original_source
title: The exchange undoes itself on all raw rooms and fixes the literal prepared source
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193, 281 and 282 and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: The exchange undoes itself on all raw rooms and fixes the literal prepared source. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_wire_exchanges_whole_gate_contents_with_the_feedback_and_places_fixed

set_option autoImplicit false

namespace Seeker.Orient283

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
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

theorem undo (s : Room) : insideEnd (insideEnd s) = s := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  have inv : ∀ j : Fin 18, slots (slots j) = j := by decide +kernel
  exact congrArg (fun j : Fin 18 => s.2.2 j) (inv i)

theorem literal (s : Room) : insideEnd (source s) = source s := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  have eq : ∀ j, Source279.direct (slots j) = Source279.direct j ∧
      Source279.owner (slots j) = Source279.owner j := by decide +kernel
  change (if Source279.direct (slots i) then s.2.1 (Source279.owner (slots i))
    else Form.cross (s.2.1 (Source279.owner (slots i)))) = _
  rw [(eq i).1,(eq i).2]
  rfl

end Seeker.Orient283
