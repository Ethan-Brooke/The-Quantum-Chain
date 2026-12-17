/-
APF Foundation Ledger — private research, Seeker 220
name: APFSeeker_AConditionalTurnOnTheHeldRingAndItsTwoOppositePairs
title: One mark wire, four held settings, a serial test and the induced way permutation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original two modulators, rows 1572 and 2279.
statement: One mark wire, four held settings, a serial test and the induced way permutation. The scope is the indicated typed action and observation family.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_settled_service_realizes_the_counted_quarter_turn_for_three_addresses

set_option autoImplicit false

namespace Seeker.Fiber220

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings Seeker.Held094
open Seeker.Domain089 (context89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)

/-- The four settled E4 states, indexed by the actual output signs. -/
def cell : Bool → Bool → RingState
  | false, false => (true, ![false,false,true,false,false,true,true,false])
  | false, true  => (false, ![false,false,true,false,true,false,false,true])
  | true, false  => (false, ![true,false,false,true,false,false,true,false])
  | true, true   => (true, ![false,true,false,true,false,false,false,true])

/-- Exclusive disjunction in the existing mark expressions. -/
def toggle (c b : Expr) : Expr :=
  .cross (.beside (.cross (.beside c b)) (.cross (.beside (.cross c) (.cross b))))

/-- Flip the input and last four gates only when the first own cell is drawn
and the first output is blank. The second ring is untouched. -/
def switch : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j =>
    if j.val = 0 ∨ (5 ≤ j.val ∧ j.val ≤ 8) then
      toggle (.cross (.beside (.cross (.var 0)) (.var 6))) (.var (2 + j.val))
    else .var (2 + j.val))

def change (m : Memory) : Memory := runWire twoModulators.dims switch m

def pulse : Word Fr gTwo gTwo :=
  Word.single (.marks (0,0) (.wire twoModulators switch))

def test : Word Fr gTwo gTwo :=
  Word.cons (.marks (0,0) (.wire twoModulators (APFMark.Words.bringIn twoModulators 8)))
    (Word.single (.marks (0,0) (.read twoModulators 0)))

/-- One family at each input. Parameter x selects one of its two opposite ways. -/
def member (a x : Bool) := cell x (if a then x else !x)

def mem (a x : Bool) := memory94 (member a x) (cell false false)
def sample (a x : Bool) := setWord94 (member a x) (cell false false)
def segment (a x : Bool) := (sample a x).append pulse
def twice (a : Bool) := (segment a false).append (segment a true)
def path (a : Bool) := Coupling.trial.append (twice a)
def cut (a x : Bool) (s : Room) : Room := (s.1, change (mem a x))
def pair (a : Bool) : FamilyN 2 := [context89 (mem a false), context89 (mem a true)]
def outPair (a : Bool) : FamilyN 2 :=
  [context89 (change (mem a false)), context89 (change (mem a true))]

/-- Swap only the two first-ring ways with first output blank. -/
def swap (w : WayN 2) : WayN 2 :=
  if w.1 = 0 ∧ w.2.1 = false then (w.1, w.2.1, !w.2.2) else w

def action (t : WayN 2 → ℤ) : WayN 2 → ℤ := fun w => t (swap w)

end Seeker.Fiber220
