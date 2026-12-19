/-
APF Foundation Ledger — private research, Seeker 295
name: APFSeeker_OneBinaryContactWithBothHeldDriveSigns
title: One binary contact controlled by the two existing held drive signs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 291, 293, 294 and master c9a3405e.
statement: One binary contact controlled by the two existing held drive signs. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_sign_tests_execute_and_restore_the_profile_on_the_original_budget
import Theorems.Thm_APFSeeker_all_sixteen_inputs_to_the_four_checks_are_available_after_one_original_service
import Theorems.Thm_APFSeeker_any_fixed_width_binary_code_for_all_the_held_pairs_needs_at_least_four_bits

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

def mixed (a : Pair) : Bool :=
  Track294.bit a != (Interface149.input a.1 && Interface149.input a.2)

def indicator (a : Pair) := mixed (leftOnly perm a)

def circuit : Wire twoModulators.dims :=
  let out := diffE (bothE oneE twoE) (bothE (.var 2) (.var 11))
  (fun i => .var i.val, fun j =>
    if j.val = 1 then out else if j.val = 2 then .cross out else .var (2+j.val))

def sense : LocalWord := .single (.marks (0,0) (.wire twoModulators circuit))
def shown (s : Room) : Room := (s.1,runWire twoModulators.dims circuit s.2)
def test (w : LocalWord) (t : Bool) :=
  (w.append sense).append (readCell (Track294.port t))

def direct (w : LocalWord) (t : Bool) :=
  ((test (w.append Fiber220.pulse) t).append (Reference292.pulse true)).append Fiber220.pulse
def returnAt (s : Room) := changed (finish (changed s))

end Seeker.Switch295
