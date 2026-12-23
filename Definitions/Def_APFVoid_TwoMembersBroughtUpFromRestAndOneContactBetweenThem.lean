/-
name: APFVoid_TwoMembersBroughtUpFromRestAndOneContactBetweenThem
title: Two members brought up from rest and one contact between them
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 039, two families and one measured answer on 096 (Closet void/two-families-096), 23 December 2026, 14:34. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Phase, Pair, base, prep, ready, matchBit, lamp, joined, meet, answer. And the answer of the contact as plus or minus one.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_each_checked_offer_resets_both_held_interiors_and_preserves_the_product
import Definitions.Def_APFVoid_TheQuestionsAllowedAtTheEndAndWhatIsReadOfThem
import Theorems.Thm_APFVoid_The_farthest_answer_that_is_paid_for_on_each_way_gives_the_number_of_rows_and_the_signed_total_which_adds_turns_over_with_its_signs_and_takes_every_whole_number

set_option autoImplicit false

noncomputable section

namespace Astra.TwoInputs096

open APFPaper1.Continuation APFOne LawsOfForm

open Seeker.Dispatch (Room keys)

open Seeker.Prepare150 (knocks reached atPhase)

open Seeker.Interface149 (eight input)

open Seeker.Keep233 (bitAt panel code stored storeWord)

open OccupiedFlight (charge charge_append)

open EmissionMultiplicity (W kept)

open HeldPortGate (acted applyWire)

open APFMark.Inside (Wire twoModulators)

abbrev Phase := Fin 4

abbrev Pair := Phase × Phase

/-- Start every pair on the same two settled phase-zero banks. -/
def base : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j =>
    PortGate093.literal (if j.val % 9=0 then false else eight 0 (UnitSeats096.gateNumber j)))

def prep (p : Pair) := ((applyWire base).append (knocks 0 p.1.val)).append (knocks 1 p.2.val)

def ready (s : Room) (p : Pair) :=
  reached 1 p.2.val (reached 0 p.1.val (acted base s))

def matchBit (a b : Bool) := (!(a || b) || !(!a || !b))

def lamp (p : Pair) : Bool :=
  let a := eight p.1 3
  let b := eight p.1 7
  if matchBit a b then !(matchBit a (eight p.2 3)) else !(matchBit a (eight p.2 7))

def joined (s : Room) (p : Pair) := stored none (ready s p)

def meet (p : Pair) := (prep p).append (storeWord none)

def answer (p : Pair) : ℤ := if lamp p then 1 else -1

end Astra.TwoInputs096
