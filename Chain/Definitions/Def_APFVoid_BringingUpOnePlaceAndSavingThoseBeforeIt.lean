/-
name: APFVoid_BringingUpOnePlaceAndSavingThoseBeforeIt
title: Bringing up one place and saving those before it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 040, each member meets each partner once on 096 (Closet void/encounters-096), 23 December 2026, 15:00. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Buffer, readSeat, saved, queue, fresh, reset, play, played, fromFirst, push, arrange, putOne, done, feed, ready. With a mark for an empty place.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheLineOfFourPlacesWrittenInTheInnerMarks
import Theorems.Thm_APFVoid_The_four_places_fit_in_sixteen_of_the_inner_marks_and_a_trial_at_an_edge_the_exchange_and_the_stop_test_are_original_words_at_the_original_keys

set_option autoImplicit false

noncomputable section

namespace Astra.Feed096

open APFPaper1.Continuation APFOne LawsOfForm

open APFMark.Inside (Wire twoModulators)

open Seeker.Dispatch (Room keys)

open Seeker.Prepare150 (knocks reached atPhase)

open Seeker.Interface149 (eight)

open Seeker.Domain089 (context89)

open OccupiedFlight (charge charge_append)

open EmissionMultiplicity (W)

open HeldPortGate (acted applyWire)

open Line096 LineWire096

open NativeGuard096 (Data data ask output law writes fee)

open Crossings096 (payload)

abbrev Buffer := Seat × Seat × Seat

def readSeat (p a b : Bool) : Seat := payload (unbox true p a b)

def saved (d : Data) : Buffer :=
  (readSeat (d 0) (d 1) (d 2),readSeat (d 3) (d 4) (d 5),readSeat (d 6) (d 7) (d 8))

def queue (s : Room) := saved (data s)

def fresh (p : Bool) (d : Data) := readSeat p (d 13) (d 17)

def reset : Wire twoModulators.dims :=
  (fun i => .var i.val,fun j => if j.val < 9 then .var (2+j.val) else TwoInputs096.base.2 j)

def play (x : Seat) := (applyWire reset).append (knocks 1 (phase x).val)

def played (s : Room) (x : Seat) := reached 1 (phase x).val (acted reset s)

def fromFirst (b : Bool × (Fin 8 → Bool)) : Buffer :=
  (readSeat b.1 (b.2 0) (b.2 1),readSeat (b.2 2) (b.2 3) (b.2 4),
    readSeat (b.2 5) (b.2 6) (b.2 7))

def push (p : Bool) (d : Data) : Data :=
  ![d 3,d 4,d 5,d 6,d 7,d 8,p,d 13,d 17,false,false,false,false,false,false,false,false,false]

def arrange (p : Bool) (d : Data) : Data :=
  pack (load (saved d).1 (saved d).2.1 (saved d).2.2 (fresh p d))

def putOne (x : Seat) (last : Bool) :=
  (play x).append (ask (fun _ => true) ((if last then arrange else push) x.isSome))

def done (s : Room) (x : Seat) (last : Bool) :=
  output (fun _ => true) ((if last then arrange else push) x.isSome) (played s x)

def feed (x y z w : Seat) :=
  (((putOne x false).append (putOne y false)).append (putOne z false)).append (putOne w true)

def ready (s : Room) (x y z w : Seat) :=
  done (done (done (done s x false) y false) z false) w true

end Astra.Feed096
