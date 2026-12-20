/-
APF Foundation Ledger — private research, Seeker 292
name: APFSeekerRelativeSignWiresAndTwoQuestionsAtTheReceiver
title: The two sign wires and the two one-way questions at the served receiver
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 221, 278 and 291, master e6e14ea4.
statement: The two sign wires and the two one-way questions at the served receiver. The original mark receiver and the supplied one-way model have different operations.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_turn_one_make_and_one_read_test_the_supplied_heading_at_one_record
import Theorems.Thm_APFSeeker_the_three_side_pairs_exhaust_the_number_profile_at_a_fixed_book

set_option autoImplicit false

namespace Seeker.Reference292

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

/-- The held signs, with no intervening change of scale. -/
def number (a : Pair) : NumG :=
  let q := vector a
  ⟨q.r,q.x,q.y,q.z⟩

/-- Vary the first heading, leave any Gaussian reference fixed. -/
def withRef (x y : ℤ) (a : Fin 4) : NumG :=
  ⟨(number (a,0)).r,(number (a,0)).x,x,y⟩

def broad (P : Fin 4 → Prop) : Prop :=
  (∀ i, ¬ P i) ∨ ∀ i j, i ≠ j → P i ∨ P j

def secondQ (k : Fin 3) : WordFrom APFTwoG.MarkWorld.Fr k :=
  ⟨(k+1)+1,.cons (.cross k) (question (k+1) false).2⟩

def firstB (a : Pair) : Bool := (a.1 != a.2+3)
def secondB (a : Pair) : Bool := (a.1 != a.2)

def bothE (x y : Expr) : Expr := .cross (.beside (.cross x) (.cross y))
def diffE (x y : Expr) : Expr :=
  .beside (bothE x (.cross y)) (bothE (.cross x) y)

/-- Inside gate 0 and gate 1 of the first ring are the two output sites.
    The signs at gates 3 and 7 on each ring survive both wires. -/
def oneE : Expr :=
  .beside (diffE (.var 6) (.var 19)) (.cross (diffE (.var 10) (.var 15)))
def twoE : Expr :=
  .beside (diffE (.var 6) (.var 15)) (diffE (.var 10) (.var 19))

def links (reset : Bool) : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j =>
    if j.val = 1 then (if reset then bothE (.var 6) (.cross (.var 10)) else oneE)
    else if j.val = 2 then (if reset then bothE (.var 6) (.var 10) else twoE)
    else .var (2+j.val))

def pulse (r : Bool) : LocalWord := .single (.marks (0,0) (.wire twoModulators (links r)))
def put (r : Bool) (s : Room) : Room := (s.1,runWire twoModulators.dims (links r) s.2)
def site (i : Fin 8) : Cells151.Cell := .inr (Timed150.j 0 i)
def flags (s : Room) := put false s
def finish (s : Room) := put true (flags s)
def checkA (w : LocalWord) := (w.append (pulse false)).append (readCell (site 0))
def checkAB (w : LocalWord) := (checkA w).append (readCell (site 1))
def runBoth (w : LocalWord) := (checkAB w).append (pulse true)
def ready (C : NNReal) (b : Bool) (w : LocalWord) :=
  InClass C gTwo (launch b) ⟨gTwo,w⟩

def prepare (w : LocalWord) :=
  ((w.append (nativeWord 1)).append (nativeWord 1)).append (nativeWord 1)
def prepared (s : Room) := after 1 (after 1 (after 1 s))

def walk (w : LocalWord) : ℕ → LocalWord
  | 0 => w
  | n+1 => (walk w n).append (nativeWord 0)
def travel (s : Room) : ℕ → Room
  | 0 => s
  | n+1 => after 0 (travel s n)

end Seeker.Reference292
