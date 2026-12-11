/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_TheRepeatedPairOfMarkReadAndHomeWriteOnTheOriginalGrid
title: One mark read and one home write offered at both return stages
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, Seeker 111A item 3, original APFOne fragments.
status: Original supplied world, two instrumented depths, fixed pair of positive actions.
statement: Only the listed cell zero is crossed. The return has the same two original fragments at each stage and an unconditional instrumented flight between them. Indices enumerate candidates.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheArmedOneAndTwoFlightWordsOfTheOriginalGrid

set_option autoImplicit false
open LawsOfForm APFMark.Inside APFPaper1.Continuation APFPaper6
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.CornerScalar (state)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord zeroGain flatFinish)
open Seeker.Service097 (LocalWord)
open Seeker.Lineage091 (flightWord91 move91)
open Seeker.Orbit101 (room101)
open Seeker.Order102 (previous102)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

namespace Seeker.Offer115

/-- The only cell redrawn is listed zero. The last operation sets its reading to true. -/
def wire (last : Bool) : Wire twoModulators.dims :=
  (fun i => if i = 0 then
     (if last then .beside (.cross .blank) (.var 0) else .cross (.var 0))
    else .var i.val, fun j => .var (2+j.val))

def stamp (last : Bool) : LocalWord := Word.single (.marks (0,0) (.wire twoModulators (wire last)))

def mark (last : Bool) (r : Room) : Room :=
  (r.1,(fun i => if i = 0 then
    (if last then .beside marked (r.2.1 0) else .cross (r.2.1 0)) else r.2.1 i, r.2.2))

/-- One outward flight with the same local clock mark used on the way back. -/
def stride : LocalWord := flightWord91.append (stamp false)
def advance (r : Room) := mark false (move91 r)

/-- No initial mark test. The service itself supplies the positive listed cell. -/
def outward (b : Bool) : LocalWord :=
  (stamp false).append (if b then stride.append stride else stride)

def first (b : Bool) (y : Room) : Room :=
  let r := advance (mark false y)
  if b then advance r else r

/-- The complete list of offered primitives at either encounter. -/
def gate (a : Bool) : Fr gTwo gTwo :=
  if a then writer site else .marks (0,0) (.read twoModulators 0)

/-- Enumerating a possible path commits neither gate to a chosen outcome. -/
def back (a d : Bool) : LocalWord :=
  .cons (gate a) (stride.append (.cons (gate d) (stamp true)))

def history (b a d : Bool) : LocalWord :=
  sameWord.val.2.append ((outward b).append (back a d))

def middle (b : Bool) (y : Room) := advance (act (gate b) (first b y))
def returned (b : Bool) (y : Room) := mark true (act (gate (!b)) (middle b y))

/-- An alternative to presenting the pair at the first encounter. -/
def continueFlight (b : Bool) : LocalWord :=
  sameWord.val.2.append ((outward b).append (stride.append (stamp true)))

end Seeker.Offer115
