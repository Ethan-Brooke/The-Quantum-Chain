/-
APF Foundation Ledger — private research, Seeker 227
name: APFSeeker_TheCommonTubeReturnFromBothProducts
title: An early home pair make and six first-way ticks before the unmodified serving word
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 562 target 1, Tube038 and the original sameWord.
statement: An early home pair make and six first-way ticks before the unmodified serving word. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_compact_097_certificate_held_two_member_families_on_the_canonical_domain_their_retained_finish_and_the_two_family_ends
import Theorems.Thm_APFSeeker_the_trial_field_statements_for_signed_circuit_records
import Theorems.Thm_APFSeeker_the_native_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.Return227

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start rawJoint target)
open APFOne.TicksBeforePair (site)
open APFOne.TurnWriter (writer writeServe)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Price086 (bill86)
open Seeker.Coupling (trial motion cutQ twiceQ)
open Seeker.Derivation (sameWord)
open Seeker.Tube038 (seat T)
open APFPaper6.TwoWaysGrid (JField zeroJ gainPair onlyAtJ tiedAt)
open APFPaper6.TwoWays (Joint2 singlet)
open APFSib.Links (tickFirstThrough tickSecondThrough)

def gain : ℤ × ℤ := (-8,8)
def recovered : Joint2 := CornerScalar.joint gain singlet
def lap (F : JField) : JField :=
  tickFirstThrough 0 (T 0) (tickFirstThrough 2 (T 2) (tickFirstThrough 1 (T 1) F))
def firstField : JField := lap (lap (tiedAt site))
def middle : Joint2 := (⟨0,0,0,-4⟩,⟨2,2,2,2⟩)

def firstThree : Word Fr gTwo gTwo :=
  .cons (.grid _ (.tick1 (0,0))) (.cons (.grid _ (.tick1 (1,0)))
    (.cons (.grid _ (.tick1 (2,0))) (.nil _)))
def six := firstThree.append firstThree
def prepare : Word Fr gTwo gTwo := .cons (writer site) six
def whole := prepare.append sameWord.val.2

def initial (b : Bool) (m : Memory) := seat T (start site b m)
def loaded (m : Memory) := Dispatch.shiftGrid (target site m) firstField
def before (m : Memory) := cutQ T (loaded m)
def written (m : Memory) : Room := CornerScalar.state gain (g := gTwo) (target site m)
def finish (m : Memory) := ServingMotion.finish (written m)

end Seeker.Return227
