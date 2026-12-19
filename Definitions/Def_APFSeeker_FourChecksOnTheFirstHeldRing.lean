/-
APF Foundation Ledger — private research, Seeker 295
name: APFSeeker_FourChecksOnTheFirstHeldRing
title: Four binary checks with a switch on the first ring alone
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 291, 293, 294 and master c9a3405e.
statement: Four binary checks with a switch on the first ring alone. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_same_original_trial_checks_each_successive_answer_with_a_moving_companion
import Theorems.Thm_APFSeeker_a_common_paid_intervention_separates_the_two_double_turn_histories
import Theorems.Thm_APFSeeker_exactly_which_extra_operations_can_reveal_the_missing_common_sign
import Theorems.Thm_APFSeeker_the_same_native_wire_has_empty_standalone_cost_and_preserves_every_recorded_side

set_option autoImplicit false

namespace Seeker.Switch295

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
open Seeker.Track294 (view turn checked)
open APFSib.Predictor (run SameFuture)

def flipAt (side key v : Bool) : Bool :=
  let c := !(!side || key)
  !(!(c || v) || !(!c || !v))

def perm (i : Fin 4) : Fin 4 :=
  if i = 2 then 3 else if i = 3 then 2 else i

def leftOnly (f : Fin 4 → Fin 4) (a : Pair) : Pair := (f a.1,a.2)

def changed (s : Room) : Room := (s.1,Fiber220.change s.2)

def command (k : Bool) (a : Pair) : Pair :=
  if k then turn a true else leftOnly perm a

/-- A turn and the old conditional wire are the only moves. None requests a check. -/
def motion : Option Bool → Pair → Pair
  | none, a => a
  | some k, a => command k a

def update : Option Bool → Room → Room
  | none, s => finish s
  | some true, s => after 0 s
  | some false, s => changed s

def offer : Option Bool → LocalWord → Pair → LocalWord
  | none, w, d => checked w (Track294.bit d)
  | some true, w, _ => w.append (nativeWord 0)
  | some false, w, _ => w.append Fiber220.pulse

def script : List (Option Bool) :=
  [none, some false, some true, none, some false, some true,
   none, some true, some false, none, some true, some false, some true, some true]

def answers : List (Option Bool) → Pair → List Bool
  | [], _ => []
  | none::ks, a => Track294.bit a :: answers ks a
  | some k::ks, a => answers ks (command k a)

def buildWord : List (Option Bool) → LocalWord → Pair → LocalWord
  | [], w, _ => w
  | k::ks, w, d => buildWord ks (offer k w d) (motion k d)

def readBack : List Bool → Pair
  | [false,true,true,true] => (0,0)
  | [false,false,true,true] => (0,1)
  | [true,false,false,false] => (0,2)
  | [true,true,false,false] => (0,3)
  | [true,true,false,true] => (1,0)
  | [false,true,false,false] => (1,1)
  | [false,false,true,false] => (1,2)
  | [true,false,true,true] => (1,3)
  | [true,false,true,false] => (2,0)
  | [true,false,false,true] => (2,1)
  | [false,true,false,true] => (2,2)
  | [false,true,true,false] => (2,3)
  | [false,false,false,false] => (3,0)
  | [true,true,true,false] => (3,1)
  | [true,true,true,true] => (3,2)
  | [false,false,false,true] => (3,3)
  | _ => (0,0)

end Seeker.Switch295
