/-
APF Foundation Ledger — private research, Seeker 308
name: APFSeeker_APairedSignFromTheTwoActualMembersBeforeTheOriginalWrite
title: A symmetric relation of both held numbers and a guarded native wire reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097.
statement: A symmetric relation of both held numbers and a guarded native wire reading. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TwoWaysToKeepAJointReadingOnTheOriginalReceiver

set_option autoImplicit false

namespace Seeker.Persistence308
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

/-- A symmetric statistic of a list. This is a diagnostic of an extra
retained relation. The comparison used by the chain is still joint97. -/
def moment (f : List (Vec 2)) : GaussianInt :=
  (f.map fun z => z 0 * z 1 * z 1).sum

def extra (x y : D) : Bool := if group97 y then x.1 else x.2

def relationCode (x y : D) : Bool × Bool × Bool :=
  if group97 x then bits97 x y else (false,extra x y,false)

def relationMemory (x y : D) : Memory := raw97 (relationCode x y)

def guardSecond (g : Bool) : Wire twoModulators.dims :=
  (fun _ => if g then .var 11 else .cross (.var 11),fun j => .var (2+j.val))

def copySign (g : Bool) : Wire twoModulators.dims :=
  (fun _ => .blank, fun j => if j = 13 then (if g then .var 6 else .var 10) else .blank)

/-- In the cancelled sector, test the second gate before copying one
of the opposite first signs. Both guard cells are blanked by the copy. -/
def offer (g : Bool) : LocalWord :=
  .cons (wire97 (guardWire97 false)) (.cons readGuard97
    (.cons (wire97 (guardSecond g)) (.cons readGuard97 (Word.single (wire97 (copySign g))))))

def relationStep (x y : D) : LocalWord :=
  if group97 x then branch97 true else offer (group97 y)

def relationPrep (x y : D) : LocalWord :=
  (setWord94 (state x) (state y)).append (relationStep x y)

def relationHistory (x y : D) : LocalWord := (relationPrep x y).append sameWord.val.2

end Seeker.Persistence308
