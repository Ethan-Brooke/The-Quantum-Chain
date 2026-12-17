/-
APF Foundation Ledger — private research, Seeker 237
name: APFSeeker_TheOrderedCoefficientOfOneHeldSignAtTheFirstRecording
title: The ordered held sign and the coefficient of a proposed link carrying the other input
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 236, Sib 570 and R191.
statement: The ordered held sign and the coefficient of a proposed link carrying the other input.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_the_same_fixed_test_executes_after_the_third_sign_is_held_and_the_old_recorder_runs_again

set_option autoImplicit false

namespace Seeker.Link237

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf thenWire)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Domain089 (context89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Knock132 Seeker.Self232 Seeker.Keep233
open Seeker.Hand234
open Seeker.Join235
open Seeker.Factor236 APFOccupant.AnyRings
open APFMark.Inside (signZ)

def localNumber (u : Signs) : GaussianInt := ⟨signZ u.1,signZ u.2⟩

def singleWay (u : Signs) : WayN 1 → ℤ :=
  fun v => if u.1 = v.2.1 ∧ u.2 = v.2.2 then 1 else 0

def offeredNumber (s : Room) (k : Fin 2) : GaussianInt :=
  numN (waysN (n := 1) (fun _ => context89 s.2 k)) 0

def chosen (m : Bool) (u : Signs) := if m then opposite u else u

def represents {L : Type*} (cross : L → GaussianInt →+ GaussianInt)
    (link : Signs → L) (m : Bool) : Prop :=
  ∀ a b, cross (link b) (localNumber a) = result m a b

end Seeker.Link237
