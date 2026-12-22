/-
name: APFVoid_TheWordOfTheTrialTheTwoLabelsPutOnTheTwoBanksAndTheSignedSumOfFourWeights
title: The word of the trial, the two labels put on the two banks, and the signed sum of four weights
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, Closet 4bef26e9a, void/raw-crossed-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. startWord, screenWord: the source and the meeting; and then the panel.
 2. pin, markPair, latched: one label for each bank, written where the flag is lit.
 3. afterOffers: read a flag, write the two labels, and read both back.
 4. signed: the weights of the two opposite pairs, less those of the two equal pairs.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_paid_profile_keeps_every_interior_test_after_any_admitted_return_to_the_two_ring_context
import Definitions.Def_APFVoid_TheSixteenEntryBankTheChosenMeetingThePanelOfFourFlagsAndTheTableOfLitFlags

set_option autoImplicit false

namespace Astra.RawCrossed316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room keys)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Lead Local see slot runAt wireAt applyWire weaken attach)

open Seeker.Cells151 (readCell)

open Seeker.Reuse116 (remaining)

open APFOne.OccupiedFlight (charge)

open Seeker.Price086 (bill86)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

def startWord (w : Local) (k on : Bool) :=
  (w.append (wireAt (sourceWire k))).append (wireAt (interaction on))

def screenWord (w : Local) (k on right : Bool) :=
  (startWord w k on).append (wireAt (panel right))

def flagPin (a b : Bool) := slot 0 (ix a) (ix b)

def query (n : Fin 18) : Local := readCell (.inr n)

/-- Two one-hot output records, physically assigned to the banks in member
    order. Only a positive joint-bin guard can reach this latch. -/
def pin (member answer : Bool) : Fin 18 :=
  if member then (if answer then 10 else 9) else (if answer then 1 else 0)

def markPair (right a b : Bool) : Lead :=
  let left := if right then b else a
  let other := if right then a else b
  (fun _ => .cross .blank,fun j =>
    if j.val = (pin false left).val ∨ j.val = (pin true other).val then taps a b false false else .blank)

def latched (z : Room) (right a b : Bool) := runAt (markPair right a b) z

def afterOffers (v : Local) (right a b : Bool) : Local :=
  let tagged := (v.append (query (flagPin a b))).append (wireAt (markPair right a b))
  (tagged.append (query (pin false (if right then b else a)))).append
    (query (pin true (if right then a else b)))

def signed (weights : Bool → Bool → ℝ) :=
  weights false true + weights true false - weights false false - weights true true

end Astra.RawCrossed316
