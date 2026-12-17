/-
APF Foundation Ledger — private research, Seeker 247
name: APFSeeker_TheTwoHeldSamplesAndAChoiceMadeByTheMarks
title: A native clock samples one held ring before and after two knocks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Past245 and Read246.
statement: A native clock samples one held ring before and after two knocks. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_actual_four_offers_on_both_old_inputs_agree_with_the_fold_but_only_one_incoming_row_test
import Theorems.Thm_APFSeeker_a_calibrated_cut_supplies_the_same_K4_answer_on_one_complete_original_trial
import Theorems.Thm_APFSeeker_no_native_offer_or_common_mark_decoder_supplies_the_missing_row_sum_bit

set_option autoImplicit false

namespace Seeker.Timing247

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD rev J)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord after)
open APFSib.JointSheets
open Seeker.Sheet222 (joint eqSign)
open Seeker.Test231 (twice testWord checked finish)
open Seeker.Homes223 (toJ toN)
open Seeker.Read246
open APFTwoG.TwoWays (firstOpen jcmul)
open LawsOfForm APFOccupant.AnyRings APFOccupant.RingWords
open APFMark.Inside (Wire twoModulators runWire drawCell readsCell firstOf secondOf signZ)

/-- Read the two equally oriented first signs in the settled input. -/
def agrees (s : Room) : Bool := (view s).1.1 == (view s).2.1.1

def selectSign : Expr := eqSign (.var 6) (.var 15)

def catchWire : Wire twoModulators.dims :=
  (fun i => if i = 0 then selectSign else .cross selectSign, sharedWire.2)

/-- A Boolean selector written in the existing mark operations. -/
def chooseCell (b x y : Expr) : Expr :=
  .beside (Test231.allOf b x) (Test231.allOf (.cross b) y)

/-- After two knocks place one still holds the early reading. -/
def takeWire : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j =>
    if j.val < 9 then chooseCell (.var 0) (.var (11+j.val)) (.var (2+j.val))
    else .var (2+j.val))

def useWire (v : Wire twoModulators.dims) : W :=
  .single (.marks (0,0) (.wire twoModulators v))

def changed (v : Wire twoModulators.dims) (s : Room) : Room :=
  (s.1,runWire twoModulators.dims v s.2)

def observe (i : Fin 2) : W := .single (.marks (0,0) (.read twoModulators i))

def captured (s : Room) := changed catchWire (Return.settled s)
def later (s : Room) := after 0 (after 0 (captured s))
def take (s : Room) := changed takeWire (later s)
def tag (s : Room) := agrees (Return.settled s)
def onset := (Return.pass Return.order).append (useWire catchWire)
def delay := onset.append twiceHere
def timed := delay.append (useWire takeWire)
def sample := timed.append twiceHere
noncomputable def served := sample.append closeWord
noncomputable def measured (A : JointM) := (sample.append (offerAll A)).append closeWord

def aim (x : D) (b : Bool) : D := if b then x else rev x

def fitsInput (q : Joint2) (i : Bool) : Prop :=
  q = CornerScalar.joint (0,2) (factors i i) ∨ q = CornerScalar.joint (0,-2) (factors i i)

end Seeker.Timing247
