/-
APF Foundation Ledger — private research, Seeker 295
name: APFSeeker_four_binary_checks_separate_all_pairs_and_the_last_move_restores_both_headings
title: Four binary checks separate all pairs and the last move restores both headings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 291, 293, 294 and master c9a3405e.
statement: Four binary checks separate all pairs and the last move restores both headings. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_FourChecksOnTheFirstHeldRing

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

theorem decode (a : Pair) : readBack (answers script a) = a := by
  rcases a with ⟨i,j⟩
  revert i j
  decide +kernel

theorem unique (a d : Pair) : answers script d = answers script a ↔ d = a := by
  refine ⟨fun h => ?_,fun e => e ▸ rfl⟩
  exact (decode d).symm.trans ((congrArg readBack h).trans (decode a))

theorem restored (a : Pair) : run motion script a = a := by
  rcases a with ⟨i,j⟩
  revert i j
  decide +kernel

theorem width (a : Pair) : (answers script a).length = 4 := rfl

end Seeker.Switch295
