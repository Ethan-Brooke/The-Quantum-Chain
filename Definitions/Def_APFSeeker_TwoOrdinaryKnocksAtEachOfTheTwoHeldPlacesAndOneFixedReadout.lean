/-
APF Foundation Ledger — private research, Seeker 309
name: APFSeeker_TwoOrdinaryKnocksAtEachOfTheTwoHeldPlacesAndOneFixedReadout
title: A single offered readout after either rest or two ordinary knocks on each ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097, 308 and the E4 half turn.
statement: A single offered readout after either rest or two ordinary knocks on each ring. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheTwoE4HalvesAndTheirTwoHeldOutputRings

set_option autoImplicit false

namespace Seeker.Persistence309
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFOne.ReturnTest APFOne.TurnWriter
open APFMark.Inside (Wire twoModulators runWire sideAt)
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)
open Seeker.Five097 (packed97 bits97 raw97 read97)
open Seeker.Groups097 (family97 group97 sum97)
open Seeker.Kin097 (testedAt97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Service097 (LocalWord)
open Seeker.Held094 (setWord94 setMemory94)
open Seeker.Families090 (cellTest90)
open Seeker.RingTest (state)
open Seeker.Five097
open Seeker.Groups097 (entry97 members97 phaseClass97 exactClass97 total97 companions97)
open Seeker.Original097 (joint97)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Note156 (numbers)
open Seeker.Persistence308
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Held094 (bits94 memory94)

open APFMark.Inside

/-- One actual mark knock on each ring. The two wires have no field action. -/
def double : LocalWord := .cons (wire97 knockSecondWire) (Word.single (wire97 knockFirstWire))
def both (m : Memory) : Memory := knockFirst (knockSecond m)
def four : LocalWord := double.append double
def changed (m : Memory) : Memory := both (both m)
def shift (doTurn : Bool) : LocalWord := if doTurn then four else .nil gTwo
def acted (doTurn : Bool) (m : Memory) : Memory := if doTurn then changed m else m

/-- One fixed sign-preserving route on the four settings BA, BC, DA and DC.
No instruction chooses a route or looks up a value on these trials. -/
def fixedOut : LocalWord := Word.single (wire97 (send false true))
def delivered (n : Memory) : Memory := runWire _ (send false true) n
def feed (x y : D) (t : Bool) : Memory := acted t (canonical97 x y)
def destination (x y : D) (t : Bool) : Memory := delivered (feed x y t)
def leg (x y : D) (t : Bool) : LocalWord :=
  ((setWord94 (state x) (state y)).append (shift t)).append fixedOut
def ordinary (x y : D) (t : Bool) := (leg x y t).append sameWord.val.2

end Seeker.Persistence309
