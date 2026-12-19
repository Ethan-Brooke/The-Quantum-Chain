/-
APF Foundation Ledger — private research, Seeker 294
name: APFSeekerSchedulesOfKnocksWithAnOptionalCompanionAlignment
title: Finite schedules of original knocks or an optional companion alignment
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, 293 and master c9a3405e.
statement: Finite schedules of original knocks or an optional companion alignment. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeekerTwoPositivePortsAfterOneOfTwoHeldKnocks
import Definitions.Def_APFSib_AMachineItsCausalStatesAndTheRingOfQuarterTurnsWithItsStrings

set_option autoImplicit false

namespace Seeker.Track294

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (readCell)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Domain089 (context89)
open APFMark.Inside (twoModulators Wire runWire)
open Seeker.Destination291
open APFTwoG (NumG)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open Seeker.Orbit101 (laps101 room101)
open Seeker.Reference292
open APFPaper6.TurnRule3 (V3)
open Seeker.Home293 (fits)
open APFTwoG.TwoWays (jquarter)

/-- Top product coordinate and the complex off-diagonal coordinate. -/
def view (a : Pair) := (top a,crossEntry a)
def shift (k : Bool) (a : Pair) := turn a k
def extend : Option Bool → Pair → Pair
  | none, a => (a.1,3)
  | some k, a => turn a k

def commanded (m : ℕ) : LocalWord → List (Option Bool) → LocalWord
  | w, [] => w
  | w, none::xs => commanded m (Home293.again w 3) xs
  | w, (some k)::xs => commanded m (move m w k) xs

def stageAt (m : ℕ) : Room → List (Option Bool) → Room
  | s, [] => s
  | s, none::xs => stageAt m (Home293.reached s 3) xs
  | s, (some k)::xs => stageAt m (arrive m s k) xs

end Seeker.Track294
