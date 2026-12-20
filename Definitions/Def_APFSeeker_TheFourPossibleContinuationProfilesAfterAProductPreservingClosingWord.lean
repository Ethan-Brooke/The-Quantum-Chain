/-
APF Foundation Ledger — private research, Seeker 311
name: APFSeeker_TheFourPossibleContinuationProfilesAfterAProductPreservingClosingWord
title: A bound by four profiles counted independently of the product labels
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, compact 097, 222–233, 307, Sib 618, master 35114ec.
statement: A bound by four profiles counted independently of the product labels. The original world is supplied. Current presentations do not change a past launch.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_two_paid_cell_tests_at_twelve_preparations_decide_product_only_access_for_every_preserving_closer

set_option autoImplicit false

namespace Seeker.Product311
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

/-- The four candidate representatives need not be assigned to particular products. -/
def fourProfiles (C : NNReal) (hr : Respects C) (x base : Room) (u : Local) : Prop :=
  ∃ reps : Signs → Local, ∀ (w : Local) (s : Room), paid C hr x w s → s.1 = base.1 →
    ∃ i, future C x (w.append u) = future C x (reps i)

end Seeker.Product311
