/-
APF Foundation Ledger — private research, Seeker 240
name: APFSeeker_TheFourProductStartsAndTheFullWordOfTheTwoDirectionTest
title: Each offered pair uses two original source factors and exactly the same serving word
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original grid, Homes223 and Relative225.
statement: Each offered pair uses two original source factors and exactly the same serving word. The native ticks and the detector offers are the specified continuations.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoUnfilteredHopsOfTheOriginalServedField

set_option autoImplicit false

namespace Seeker.Fork240

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFMark.Inside (twoModulators)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Price086 (bill86)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)

/-- The individual factors from FirstPairRecord.rawJoint, before selecting the two
original diagonal settings. The two other pairings are supplied controls. -/
def factors (i j : Bool) : TwoWays.Joint2 :=
  TwoWays.pairOf ⟨1,0,if i then 1 else -1,0⟩ ⟨if j then -1 else 1,0,1,0⟩

noncomputable def cross (i j : Bool) : Room :=
  LoadedInlet.blank named83 (onlyAtJ site site (factors i j))

def ready (x : Room) := ServingMotion.finish (act (TurnWriter.writer site) (Match128.six x))

def history (C : NNReal) (hr : Respects C) (x : Room) (w : Word Fr gTwo gTwo)
    (y : Room) (spent : Finset (Rec gTwo)) (n : NNReal) : Prop :=
  Executes step w x y ∧ Return.satisfies C hr y ∧ charge w = spent ∧
  (∀ ε, bill86 ε w = n * ε) ∧ (InClass C gTwo x ⟨gTwo,w⟩ ↔ n ≤ cap C gTwo) ∧
  ∀ {t : Ctx} (v : Word Fr gTwo t), InClass C gTwo x ⟨t,w.append v⟩ ↔
    (∃ z, Executes step v y z) ∧ calibration gTwo (spent ∪ charge v) ≤ cap C gTwo

end Seeker.Fork240
