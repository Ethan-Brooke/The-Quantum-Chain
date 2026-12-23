/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_the_first_column_on_each_of_the_two_physical_outputs_is_the_corresponding_integer_number
title: The actual two outputs supply exactly the two candidate integer readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: The actual two outputs supply exactly the two candidate integer readings. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_both_member_knocks_preserve_a_lost_array_exactly_as_needed_to_split_its_two_parts
import Definitions.Def_APFSeeker_TheAdmittedChoicesOfWhichJointInformationToKeepAfterTheTwoPortExperiment

set_option autoImplicit false

namespace Seeker.Close318

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open APFMark.Inside (signZ drawCell knockFirstWire knockSecondWire)
open Seeker.Test231
open Seeker.Meet317 Seeker.Loss318

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Local}

theorem present (p : paid C hr x w s) (d : Bool) :
    port (last s) d = part d (joint s.2) := by
  obtain ⟨_,_,a,b,_⟩ := experiment p
  cases d
  · exact a
  · exact b

theorem identify (p : paid C hr x w s) (q : paid C hr x v t) (d : Bool) :
    (∀ i, port (last s) d i 0 = port (last t) d i 0) ↔
      number d (joint s.2) = number d (joint t.2) := by
  rw [present p,present q,partValue,partValue]
  constructor
  · intro e
    have a := e 0
    have b := e 1
    ext
    · cases d <;> exact a
    · cases d <;> exact b
  · intro h
    rw [h]
    exact fun _ => rfl

end Seeker.Close318
