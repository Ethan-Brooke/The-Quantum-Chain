/-
APF Foundation Ledger — private research, Seeker 199
name: APFSeeker_the_next_native_tick_gathers_two_raw_readings_at_the_named_site
title: Two raw neighboring rows suffice for the split in a native second tick
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 500, Part 10, Seeker 091, 138 and 198, the original B06 launch and cyclic tick.
statement: Two raw neighboring rows suffice for the split in a native second tick. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoNeighboringSitesBeforeTheOriginalPairWrite

set_option autoImplicit false

namespace Seeker.Neighbors199

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField tickSecond zeroJ)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFSib.Undoing (Raw famSum splitA splitB)
open APFSib.Links (trueFrom)

open APFSib.Undoing (raw_trueFrom relay_splits trueFrom_famPlus famSum_pair the_splits_are_rooms)

theorem row (u v : Num4) (hu : Raw u) (hv : Raw v) :
    Raw (takeRow u v splitA) ∧ Raw (takeRow u v splitB) ∧
    trueFrom (MarkWorld.relay u) (MarkWorld.relay v) =
      famSum [takeRow u v splitA, takeRow u v splitB] := by
  obtain ⟨lu,ru,_⟩ := the_splits_are_rooms hu
  obtain ⟨lv,rv,_⟩ := the_splits_are_rooms hv
  refine ⟨raw_trueFrom lu lv,raw_trueFrom ru rv,?_⟩
  rw [famSum_pair,relay_splits,relay_splits,trueFrom_famPlus]
  rfl

theorem localTick (F : JField) (k : Fin 3) (p : V3)
    (u : rawRows (F site (behind k p))) (v : rawRows (F site (ahead k p))) :
    gather F k p (tickSecond k F site p) := by
  obtain ⟨a,b,h⟩ := row _ _ u.1 v.1
  obtain ⟨c,d,j⟩ := row _ _ u.2 v.2
  exact ⟨u,v,⟨a,c⟩,⟨b,d⟩,h,j⟩

end Seeker.Neighbors199
