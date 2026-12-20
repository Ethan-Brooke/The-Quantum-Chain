/-
APF Foundation Ledger — private research, Seeker 294
name: APFSeekerTwoPositivePortsAfterOneOfTwoHeldKnocks
title: Complementary native outputs and a sequence of knocks with a check after each
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, 293 and master c9a3405e.
statement: Complementary native outputs and a sequence of knocks with a check after each. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_forward_or_wait_rule_is_unique_and_three_rounds_are_sharp
import Theorems.Thm_APFSeeker_the_same_reference_sequence_joins_formerly_distinct_original_histories
import Theorems.Thm_APFSeeker_the_old_sign_and_both_relative_reads_succeed_in_series_after_the_gate_check
import Theorems.Thm_APFSeeker_the_actual_matrix_and_a_balanced_product_determine_the_two_phases_up_to_one_common_sign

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

/-- True chooses the first ring. False chooses its companion. -/
def turn (a : Pair) (k : Bool) : Pair :=
  if k then (a.1+1,a.2) else (a.1,a.2+1)

def index (k : Bool) : Fin 2 := if k then 0 else 1
def bit (a : Pair) := firstB a && secondB a

def advanceBy : Pair → List Bool → Pair
  | a, [] => a
  | a, k::ks => advanceBy (turn a k) ks

def report : Pair → List Bool → List Bool
  | _, [] => []
  | a, k::ks => bit (turn a k) :: report (turn a k) ks

def recover : Pair → List Bool → List Bool
  | _, [] => []
  | a, t::ts =>
    let k := decide (bit (turn a true) = t)
    k :: recover (turn a k) ts

def contact : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j =>
    if j.val = 1 then bothE oneE twoE
    else if j.val = 2 then .cross (bothE oneE twoE)
    else .var (2+j.val))
def sense : LocalWord := .single (.marks (0,0) (.wire twoModulators contact))
def shown (s : Room) : Room := (s.1,runWire twoModulators.dims contact s.2)
def port (t : Bool) := site (if t then 0 else 1)
def ask (w : LocalWord) (t : Bool) := (w.append sense).append (readCell (port t))
def checked (w : LocalWord) (t : Bool) := (ask w t).append (pulse true)

/-- Each scheduled move is one original ring knock followed by a fixed number of laps. -/
def move (m : ℕ) (w : LocalWord) (k : Bool) :=
  (w.append (nativeWord (index k))).append (laps101 m)
def arrive (m : ℕ) (s : Room) (k : Bool) := room101 m (after (index k) s)

def play (m : ℕ) : LocalWord → List (Bool × Bool) → LocalWord
  | w, [] => w
  | w, p::ps => play m (checked (move m w p.1) p.2) ps
def endAt (m : ℕ) : Room → List Bool → Room
  | s, [] => s
  | s, k::ks => endAt m (finish (arrive m s k)) ks

def joint (a : Pair) := separate embedding embedding a
def afterTwo (a : Pair) (k : Bool) := turn (turn a k) k
def twiceWord (w : LocalWord) (k : Bool) :=
  (w.append (nativeWord (index k))).append (nativeWord (index k))
def twiceRoom (s : Room) (k : Bool) := after (index k) (after (index k) s)

end Seeker.Track294
