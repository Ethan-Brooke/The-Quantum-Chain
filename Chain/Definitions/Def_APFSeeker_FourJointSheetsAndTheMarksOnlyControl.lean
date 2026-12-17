/-
APF Foundation Ledger — private research, Seeker 224
name: APFSeeker_FourJointSheetsAndTheMarksOnlyControl
title: The four joint sheets and a second way to execute the same mark changes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, Homes223.
statement: The four joint sheets and a second way to execute the same mark changes. The assembly is mathematical.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_one_drive_and_the_late_probe_keep_the_whole_spent_union

set_option autoImplicit false

namespace Seeker.Sheets224

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFMark.Inside (twoModulators sideAt)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (pairF JField)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (whereAt endpoint spent)
open Seeker.Knock132 (afterMem nativeWord after)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFSib.JointSheets

open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.Homes223 (ready setup turned kick)
open Seeker.Split146 (pre gain key packetKey)
open Seeker.TwoHomes145 (extra)


open Seeker.First224
open Seeker.Homes223 (retag restore spectator)

abbrev Sheets := V3 → V3 → Bool → Bool → JointM

def pack (u v : GaussianInt) : Num4 := ⟨u.re,u.im,v.re,v.im⟩

/-- One sheet per pair of headings, assembled in the existing order. -/
def assemble (f : Sheets) : JField := fun p q =>
  let h := fun i j => productReading (f p q i j)
  (pack (h true true) (h true false), pack (h false true) (h false false))

def liftKnock (k : JointM → JointM) (f : Sheets) : Sheets :=
  fun p q i j => k (f p q i j)

def load (s : Room) (f : Sheets) : Room := ((s.1.1,assemble f),s.2)

def quiet (tag : Bool) : Word Fr gTwo gTwo :=
  (((asked true).append (nativeWord 1)).append (nativeWord 0)).append (restore (spectator tag))

def still (tag : Bool) (s : Room) : Room := (s.1,retag tag s.2)

def control (a tag : Bool) :=
  (early a).append (((Split146.get true).append setup).append (quiet tag))

def witness (a tag : Bool) (m : Memory) := still tag (ready (normalized a m))

def headValue (s : Room) : GaussianInt :=
  let z := (s.1.2 site remote).1
  ⟨z.r,z.x⟩

end Seeker.Sheets224
