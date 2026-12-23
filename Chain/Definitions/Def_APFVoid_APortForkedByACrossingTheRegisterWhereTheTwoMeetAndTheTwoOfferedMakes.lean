/-
name: APFVoid_APortForkedByACrossingTheRegisterWhereTheTwoMeetAndTheTwoOfferedMakes
title: A port forked by a crossing, the register where the two meet, and the two offered makes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. CPair, blank, forkIn, forkOut, through, tap: a complex entry, a blank book, and a crossing used as a fork.
 2. port, inletBook, feed, split, acquire, mark, read, arm, back: the entries, the register, the makes, the reads, the field.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheWholeKeptSetWithATerminalWordAndAnOfferPaidInsideACapacity
import Theorems.Thm_APFVoid_with_both_lane_contacts_a_terminal_word_costs_five_and_its_new_addresses_and_no_price_buys_the_sign_there

set_option autoImplicit false

namespace Astra.PortComparer093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TicksBeforePair (site)

open Seeker.Ports093 (port93)

open TwoWaysGrid (JField)

open InletRecords093 (component input)

open InletRelay093 (goalField)

open Seeker.Dispatch (Room)

abbrev CPair := ℤ × ℤ

def blank : MarkWorld.Rc → Bool := fun _ => false

def forkIn (a : CPair) : MarkWorld.St := (blank,⟨a.1,a.2,0,0⟩)

def forkOut (a : CPair) := MarkWorld.act (.cross 0) (forkIn a)

def through (a : CPair) : CPair := ((forkOut a).2.r,(forkOut a).2.x)

def tap (a : CPair) : CPair := ((forkOut a).2.y,(forkOut a).2.z)

def port (F : JField) (d : Bool) := component (F site (port93 d)) 1

def inletBook := (InletRecords093.after PortFlight093.seed 1).1

def feed (F : JField) : MarkWorld.St :=
  let a := tap (port F false)
  let b := tap (port F true)
  (inletBook,⟨a.1,a.2,b.1,b.2⟩)

def split (x : MarkWorld.St) := MarkWorld.act (.cross 2) (MarkWorld.act (.cross 1) x)

def acquire (b : Bool) : Word MarkWorld.Fr 1 0 :=
  .cons (.cross 1) (.cons (.cross 2) (.single (.mk 0 b)))

def mark (b : Bool) (F : JField) := MarkWorld.act (.mk 0 b) (split (feed F))

def read (b : Bool) : Word MarkWorld.Fr 0 0 := .single (.rd 0 b)

def arm (b : Bool) := if b then InletRelay093.Setting.like else .opposed

/-- The field returned by the two through ports, including every other joint component. -/
def back (F : JField) : JField := fun p q =>
  let a := F p q
  if p=site ∧ (q=port93 false ∨ q=port93 true) then
    let z := through (component a 1)
    (⟨a.1.r,a.1.x,z.1,z.2⟩,a.2)
  else a

end Astra.PortComparer093
