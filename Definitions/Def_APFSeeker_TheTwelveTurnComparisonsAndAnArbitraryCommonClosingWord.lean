/-
APF Foundation Ledger — private research, Seeker 311
name: APFSeeker_TheTwelveTurnComparisonsAndAnArbitraryCommonClosingWord
title: Twelve comparisons of two turns on one supplied paid sector
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, compact 097, 222–233, 307, Sib 618, master 35114ec.
statement: Twelve comparisons of two turns on one supplied paid sector. The original world is supplied. Current presentations do not change a past launch.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_at_every_paid_held_cut_exactly_one_of_the_two_tests_separates_the_two_knocks_until_storage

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

/-- Any fixed continuation, including one with partial execution. -/
def factors (C : NNReal) (hr : Respects C) (x base : Room) (u : Local) : Prop :=
  ∀ (w v : Local) (s t : Room), paid C hr x w s → paid C hr x v t →
    s.1 = base.1 → t.1 = base.1 → reading s = reading t →
    future C x (w.append u) = future C x (v.append u)

/-- The closing word preserves the original sector and its product, at the full price. -/
def closing (C : NNReal) (hr : Respects C) (x base : Room) (u : Local) : Prop :=
  ∀ (w : Local) (s : Room), paid C hr x w s → s.1 = base.1 →
    ∃ z, paid C hr x (w.append u) z ∧ z.1 = base.1 ∧ reading z = reading s

/-- One paid witness per selected pair of signs suffices. -/
def samples (C : NNReal) (hr : Respects C) (x base : Room) (u : Local) (P : Local → Local → Prop) : Prop :=
  ∀ a : Signs, a ≠ (false,true) → ∀ b : Signs, ∃ (w : Local) (s : Room),
    paid C hr x w s ∧ s.1 = base.1 ∧ signAt s 0 = a ∧ signAt s 1 = b ∧
    P ((w.append (nativeWord 0)).append u) ((w.append (nativeWord 1)).append u)

def onlyProduct (C : NNReal) (hr : Respects C) (x base : Room) (u : Local) : Prop :=
  ∀ (w v : Local) (s t : Room), paid C hr x w s → paid C hr x v t →
    s.1 = base.1 → t.1 = base.1 →
    (future C x (w.append u) = future C x (v.append u) ↔ reading s = reading t)

end Seeker.Product311
