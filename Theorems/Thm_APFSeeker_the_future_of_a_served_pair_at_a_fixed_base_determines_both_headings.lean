/-
APF Foundation Ledger — private research, Seeker 296
name: APFSeeker_the_future_of_a_served_pair_at_a_fixed_base_determines_both_headings
title: The future of a served pair at a fixed base determines both headings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 278, 291, 294, 295 and master c9a3405e.
statement: The future of a served pair at a fixed base determines both headings. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_OneSwitchForChoosingBetweenOppositePairsOnTheServedSector

set_option autoImplicit false

namespace Seeker.Fold296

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
open Seeker.Contact (Memory)
open APFMark.Inside (drawCell sideAt)
open Seeker.Track294 (afterTwo twiceRoom twiceWord)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair} {v : LocalWord} {t : Room} {d : Pair}

theorem necessary (h : served C hr b w s a) (k : served C hr b v t d)
    (e : future C b w v) : a = d := by
  apply Frame194.recover h k
  rw [← Cells151.fromPrefix C _ s w h.1.1 h.1.2.2.2.1,
    ← Cells151.fromPrefix C _ t v k.1.1 k.1.2.2.2.1]
  exact funext fun q => propext (e q)

theorem futureIff (h : served C hr b w s a) (k : served C hr b v t d) (g : s.1 = t.1) :
    future C b w v ↔ a = d := by
  refine ⟨necessary h k,?_⟩
  rintro rfl
  exact (coincide h k g).2.2.2.2

theorem joinedIff (h : served C hr b w s a) (k : served C hr b v t d) (g : s.1 = t.1) :
    Withdraw191.joined C hr b w v s t ↔ a = d := by
  refine ⟨fun j => necessary h k j.2.2.2.2,?_⟩
  rintro rfl
  exact coincide h k g

end Seeker.Fold296
