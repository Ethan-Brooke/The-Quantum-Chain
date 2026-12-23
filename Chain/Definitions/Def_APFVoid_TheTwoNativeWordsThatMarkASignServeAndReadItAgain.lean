/-
name: APFVoid_TheTwoNativeWordsThatMarkASignServeAndReadItAgain
title: The two native words that mark a sign, serve, and read it again
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. root, make, read, key, acquire, tagged: the start, one make, one read, its address, and the first record.
 2. afterTag, turned, ready, prep, history, offer: the rest of each word, its rooms, and the whole offer.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheTwoSuppliedFieldsThePlacesTheyLightAndTheSteeredField
import Theorems.Thm_APFVoid_flown_six_ticks_the_two_signed_fields_light_two_different_places_and_each_leaves_the_others_place_dark

set_option autoImplicit false

namespace Astra.NativeKeeper093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TicksBeforePair (site)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Trial150 (LocalWord)

open Seeker.Derivation (sameWord)

open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

open PortDelivery093 (finish)

open NativeFringe093

def root (d : Bool) (m : Memory) : Room := ((fun _ => false,input d),m)

def make (q : V3) (s : Bool) : Fr gTwo gTwo := .grid _ (.mk _ false q s)

def read (q : V3) (s : Bool) : LocalWord := .single (.grid _ (.rd _ false q s))

def key (q : V3) (s : Bool) := TiedGrid.wayRec false gTwo.1 q s

def acquire (d : Bool) : LocalWord := (laps101 2).append (.single (make (contact d) true))

def tagged (d : Bool) (m : Memory) := act (make (contact d) true) (room101 2 (root d m))

def afterTag : Bool → LocalWord
  | false => laps101 2
  | true => ((laps101 1).append (.single (make bend false))).append (laps101 1)

def turned (m : Memory) := act (make bend false) (room101 1 (tagged true m))

def ready (d : Bool) (m : Memory) : Room :=
  if d then room101 1 (turned m) else room101 2 (tagged false m)

def prep (d : Bool) : LocalWord := (acquire d).append (afterTag d)

noncomputable def history (d : Bool) : LocalWord := (prep d).append sameWord.val.2

/-- Whole native offer, with the same terminal question available after either service. -/
noncomputable def offer (d t : Bool) : LocalWord := (history d).append (read (contact t) true)

end Astra.NativeKeeper093
