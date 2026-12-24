/-
name: APFVoid_TwoKnocksInTurnWithTheCouplingWireLeftOut
title: Two knocks in turn with the coupling wire left out
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: definitions only.
statement: in words.
 localTest: the trial without the coupling, and its question.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_S342_TheContactThatPassesAWaitingChangeToTheOtherDrive
import Theorems.Thm_APFSeeker_one_crossing_at_a_settled_modulator_is_one_forward_quarter_turn_and_one_fixed_wire_gives_it_to_both_rings_from_either_side

set_option autoImplicit false

namespace Astra.Cell17OriginalJoint

open APFOne Seeker

open Seeker.Dispatch (Room)

open Seeker.Refine314 (Offer)

open Seeker.Keep233 (signAt spin signOther)

open Seeker.Self232 (paid)

open Seeker.Reuse116 (remaining)

open Seeker.Cancel321 (base)

open Seeker.Fifth321 (oldBit)

open Seeker.Control342 (localWord localEnd)

open Seeker.Domain089 (serveThenSettle89)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Astra.Apparatus316

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

/-- First offer pin k, settle, then offer B (pin 1) and settle. Use the
    original positive cell-17 suffix, testing it at the paid cut. -/
def localTest (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room) (k : Fin 2) :=
  let v := (w.append (localWord k)).append (localWord 1)
  let z := localEnd 1 (localEnd k s)
  paid C hr x v z ∧ (remaining C x v ⟨gTwo,oldBit⟩ ↔ k = 1) ∧
    (k = 1 → paid C hr x (v.append oldBit) z)

end Astra.Cell17OriginalJoint
