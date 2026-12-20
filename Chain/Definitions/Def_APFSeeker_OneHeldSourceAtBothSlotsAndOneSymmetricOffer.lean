/-
APF Foundation Ledger — private research, Seeker 232
name: APFSeeker_OneHeldSourceAtBothSlotsAndOneSymmetricOffer
title: Copy the first settled ring into both slots and compare corresponding signs without distinguishing the slots
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 568, Auditor 206, Seeker 132, 222 and 231A.
statement: Copy the first settled ring into both slots and compare corresponding signs without distinguishing the slots.
note: Supplied receiver and separate algebra. No adoption of a physical copy identification or new premise.
-/
import Theorems.Thm_APFSeeker_one_paid_test_separates_the_two_native_knocks_on_the_original_served_trial

set_option autoImplicit false

namespace Seeker.Self232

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

/-- A chosen ordinary wire. Read all nine raw cells of the first interior into both slots. -/
def duplicate : Wire twoModulators.dims :=
  (fun _ => .cross .blank, fun j => .var (2 + j.val % 9))

def prepare : Word Fr gTwo gTwo :=
  Word.single (.marks (0,0) (.wire twoModulators duplicate))

def twins (s : Room) : Room := (s.1, runWire twoModulators.dims duplicate s.2)

/-- The same comparison before and after the next addressed knock. -/
def compareSigns : Wire twoModulators.dims :=
  (fun _ => .beside (eqSign (.var 6) (.var 15)) (eqSign (.var 10) (.var 19)),
    fun j => .var (2 + j.val))

def probe : Word Fr gTwo gTwo :=
  Word.cons (.marks (0,0) (.wire twoModulators compareSigns))
    (Word.single (.marks (0,0) (.read twoModulators 0)))

def readAt (s : Room) : Room := (s.1, runWire twoModulators.dims compareSigns s.2)

def dot (A : JointM) : ℤ := A 0 0 + A 1 1

def payYes (s : Room) : Prop := 0 ≤ dot (joint s.2)

def drawn (s : Room) : Prop := ∀ j : Fin 2, value (s.2.1 j) = true

def ready := serveThenSettle89.append prepare
def side (k : Fin 2) := ready.append (nativeWord k)
def early (k : Fin 2) := (side k).append probe
def late (k : Fin 2) := (early k).append (nativeWord 0)
def finalWord (k : Fin 2) := (late k).append probe

def spun (s : Room) (k : Fin 2) := after k (twins s)
def earlyRoom (s : Room) (k : Fin 2) := readAt (spun s k)
def lateRoom (s : Room) (k : Fin 2) := after 0 (earlyRoom s k)

def live (C : NNReal) (hr : Respects C) (s : Room) : Prop :=
  satisfies C hr s ∧ drawn s ∧ ∀ j, held (context89 s.2 j)

/-- All prefixes start at the same launch, never with a reset bill. -/
def paid (C : NNReal) (hr : Respects C) (x : Room) (w : Word Fr gTwo gTwo) (z : Room) : Prop :=
  Executes step w x z ∧ InClass C gTwo x ⟨gTwo,w⟩ ∧ live C hr z ∧
  charge w = keys ∧ (∀ ε, bill86 ε w = 3 * ε) ∧
  ∀ {t : Ctx} (u : Word Fr gTwo t),
    InClass C gTwo x ⟨t,w.append u⟩ ↔
      (∃ v, Executes step u z v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo

end Seeker.Self232
