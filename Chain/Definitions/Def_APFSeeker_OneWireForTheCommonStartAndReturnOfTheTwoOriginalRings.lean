/-
APF Foundation Ledger — private research, Seeker 279
name: APFSeeker_OneWireForTheCommonStartAndReturnOfTheTwoOriginalRings
title: A single local redraw of the two interiors from their respective listed cells at the phase zero layout
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 278 and the original joined world, wires, held pair and clock laps on master d43787a4.
statement: A single local redraw of the two interiors from their respective listed cells at the phase zero layout. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_HeldOrderDistinguishedByTheMarkAndInvisibleToAllGridWords

set_option autoImplicit false

namespace Seeker.Source279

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
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

/-- Each block is the input followed by gates 0 to 7. -/
def owner (j : Fin 18) : Fin 2 := if j.val < 9 then 0 else 1

/-- Input low. The high gates of phase zero are 0, 3 and 6. -/
def direct (j : Fin 18) : Bool := decide (j.val % 3 = 1)

/-- Choose the wiring once. Every interior reads only its own listed form
    or its crossing. No variable denotes the history, the grid or a saved form. -/
def redraw : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j =>
    let e := Expr.var (owner j).val
    if direct j then e else .cross e)

def resetWord : LocalWord :=
  .single (.marks (0,0) (.wire twoModulators redraw))

def layout (a : Fin 2 → Form) : Memory :=
  (a, fun j => if direct j then a (owner j) else Form.cross (a (owner j)))

def source (s : Room) : Room := (s.1,layout s.2.1)

/-- These two histories have the very same flight and come from one prefix. -/
def leftWord (w : LocalWord) (n : ℕ) : LocalWord :=
  ((jPath w).append mirrorWord).append (laps101 n)

def rightWord (w : LocalWord) (n : ℕ) : LocalWord :=
  (jPath (w.append mirrorWord)).append (laps101 n)

def leftEnd (s : Room) (n : ℕ) : Room := room101 n (mirror (jRoom s))
def rightEnd (s : Room) (n : ℕ) : Room := room101 n (jRoom (mirror s))

end Seeker.Source279
