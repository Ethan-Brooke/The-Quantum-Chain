/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 138
name: APFSeeker_TheHeldGridForHeldRingAndOriginalService
title: Held grid in the held ring and original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 138, HeldGrid138.lean and its original source and build records.
statement: Exact existing named service statement, factored out solely to retain its complete physical specification alongside the new observation about the same cut.
-/
import Theorems.Thm_APFSeeker_the_original_settled_service_realizes_the_counted_quarter_turn_for_three_addresses

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge)

open APFPaper5.K1.SideAndRing (held)

open APFOccupant.RingWords APFOccupant.AnyRings

open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)

open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Return (cls satisfies)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Knock132 (after nativeWord wholeWord)

namespace Seeker.HeldGrid138

/-- A coordinate of the actual singleton family of two rings at this room. -/
noncomputable def ringValue (k : Fin 2) (s : Room) : ℂ :=
  toCN (numN (tallyN (family89 s.2))) k

/-- Exact existing named service statement, factored out solely to retain its
complete physical specification alongside the new observation about the same cut. -/
def OriginalRun (C : NNReal) (hr : Respects C) (b : Bool) (k : Fin 2) : Prop :=
  let x := start site b named83
  let s := afterService89 named83
  let z := after k s
  (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
  sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
  sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ InClass C gTwo x sameWord.val ∧
  Executes step Coupling.trial x (flatFinish named83) ∧
  step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
  cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
  Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
  satisfies C hr (flatFinish named83) ∧
  Executes step Load084.sweep84 (flatFinish named83) s ∧ charge Load084.sweep84 = ∅ ∧
  Executes step serveThenSettle89 x s ∧ satisfies C hr s ∧ (∀ j, held (context89 s.2 j)) ∧
  Executes step (nativeWord k) s z ∧ z.1 = s.1 ∧ (∀ j, held (context89 z.2 j)) ∧
  ringValue k z = Complex.I * ringValue k s ∧ ringValue k z ≠ ringValue k s ∧
  (∀ j : Fin 2, j ≠ k → ringValue j z = ringValue j s) ∧
  Executes step (wholeWord k) x z ∧ InClass C gTwo x ⟨gTwo,wholeWord k⟩ ∧ satisfies C hr z ∧
  charge (nativeWord k) = {inrE gTwo k} ∧ charge (wholeWord k) = keys ∧
  (∀ ε : NNReal, bill86 ε (wholeWord k) = 3 * ε) ∧
  (∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,(wholeWord k).append u⟩ ↔
    (∃ v, Executes step u z v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo)

end Seeker.HeldGrid138
