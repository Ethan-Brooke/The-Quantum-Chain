/-
APF Foundation Ledger — private research, Seeker 234
name: APFSeeker_TheTwoHeldSignTestsAndTwoNativeRecorders
title: Two tests for losing individual distinctions and two fixed recorders on the same held inputs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 233.
statement: Two tests for losing individual distinctions and two fixed recorders on the same held inputs.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_the_same_served_room_exhibits_both_the_paid_joint_record_and_the_fixed_word_obstruction
import Theorems.Thm_APFSeeker_turn_sharing_for_a_reading_of_the_reached_signs_is_exactly_dependence_on_the_joint_product

set_option autoImplicit false

namespace Seeker.Hand234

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

/-- Which of the two opposite pairs contains this sign pair. -/
def band (a : Signs) : Bool := a.1 == a.2

def stable {A : Type} (F : Signs → Signs → A) : Prop :=
  ∀ a b c d, F a b = F c d →
    F (spin a) b = F (spin c) d ∧ F a (spin b) = F c (spin d)

/-- Each of the two separate parities fails to be a function of the answer.
The witnesses need not be the same. -/
def lost {A : Type} (F : Signs → Signs → A) : Prop :=
  (∃ a b c d, F a b = F c d ∧ band a ≠ band c) ∧
  (∃ a b c d, F a b = F c d ∧ band b ≠ band d)

def diagonal {A : Type} (F : Signs → Signs → A) : Prop :=
  ∃ a b, F (spin a) (spin b) ≠ F a b

def seesHalf {A : Type} (F : Signs → Signs → A) : Prop :=
  ∃ a b, F (spin (spin a)) b ≠ F a b

def commonTurn {A : Type} (F : Signs → Signs → A) : Prop :=
  ∀ a b, F (spin a) b = F a (spin b)

def opposite (b : Signs) : Signs := (b.1,!b.2)

def result (diff : Bool) (a b : Signs) : GaussianInt :=
  times a (if diff then opposite b else b)

def exactFor {A : Type} (F : Signs → Signs → A) (diff : Bool) : Prop :=
  ∀ a b c d, F a b = F c d ↔ result diff a b = result diff c d

/-- A substitution in the reading expression only. It is never a separate command. -/
def subSign : Wire twoModulators.dims :=
  (fun i => .var i.val,fun j =>
    if j.val = 17 then .cross (.var 19) else .var (2 + j.val))

def view (diff : Bool) (s : Room) : Room :=
  if diff then (s.1,runWire twoModulators.dims subSign s.2) else s

def writeSigns (diff : Bool) : Wire twoModulators.dims :=
  if diff then thenWire twoModulators.dims subSign (storeWire none) else storeWire none

def recorder (diff : Bool) : Word Fr gTwo gTwo :=
  Word.single (.marks (0,0) (.wire twoModulators (writeSigns diff)))

def finish (diff : Bool) (s : Room) : Room := stored none (view diff s)

def both := (nativeWord 0).append (nativeWord 1)
def together (s : Room) : Room := after 1 (after 0 s)

end Seeker.Hand234
