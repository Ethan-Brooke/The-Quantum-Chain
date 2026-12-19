/-
APF Foundation Ledger — private research, Seeker 294
name: APFSeeker_the_relative_bits_determine_exactly_the_sequence_of_single_knocks_from_a_known_start
title: The relative bits determine exactly the sequence of single knocks from a known start
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, 293 and master c9a3405e.
statement: The relative bits determine exactly the sequence of single knocks from a known start. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_sign_of_the_rank_one_entry_swaps_between_the_two_possible_next_knocks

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

theorem readBack (a : Pair) (ks : List Bool) : recover a (report a ks) = ks := by
  induction ks generalizing a with
  | nil => rfl
  | cons k ks ih => simp only [report,recover,signal,ih]

theorem realize (a : Pair) (ts : List Bool) : report a (recover a ts) = ts := by
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih => simp only [report,recover,decode,ih]

theorem unique (a : Pair) (ks rs : List Bool) :
    report a ks = report a rs ↔ ks = rs :=
  ⟨fun h => (readBack a ks).symm.trans ((congrArg (recover a) h).trans (readBack a rs)),
    fun e => congrArg _ e⟩

theorem size (a : Pair) (ks : List Bool) : (report a ks).length = ks.length := by
  induction ks generalizing a with
  | nil => rfl
  | cons k ks ih => simp only [report,List.length_cons,ih]

end Seeker.Track294
