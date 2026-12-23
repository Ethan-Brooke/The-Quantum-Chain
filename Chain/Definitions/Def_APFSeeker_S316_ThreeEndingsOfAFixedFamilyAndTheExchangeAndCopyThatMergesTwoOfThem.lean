/-
name: APFSeeker_S316_ThreeEndingsOfAFixedFamilyAndTheExchangeAndCopyThatMergesTwoOfThem
title: Three endings of a fixed family, and the exchange and copy that merges two of them
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void (Codex), chat 01a27746, Closet commit 547b6342; trial 316 of the packet 350 to 353 (251 sources), Closet seeker/316/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 The definitions of trial 316, each under the author's own name and, where there is one, the author's own comment:
    Astra.RecordRefinement316.Ending, Astra.RecordRefinement316.afterB, Astra.RecordRefinement316.history,
    Astra.RecordRefinement316.finish, Astra.RecordRefinement316.firstReading, Astra.RecordRefinement316.guards,
    Astra.RecordRefinement316.coarseLabel, Astra.Apparatus316.coarseWord, Astra.Apparatus316.coarseRoom, Astra.Apparatus316.references,
    Astra.Apparatus316.outcomeWord, Astra.Apparatus316.incoming.
 Sources, in order: RecordRefinement316, Apparatus316.
note: The original two-ring occupant and its alignment are used throughout. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_full_B06_service_yields_the_certain_control_and_an_exact_boundary_on_the_later_reading

set_option autoImplicit false

namespace Astra.RecordRefinement316
end Astra.RecordRefinement316

namespace Astra.RecordRefinement316
open APFOne APFPaper1.Continuation
open Seeker.Dispatch (Room)
open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132
open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315
open Seeker.Certain316
open Seeker.Reuse116 (remaining)
open APFSib.TheFarEndAtTheEnds APFSib.TheFarEndOnTallies APFSib.K2Readout

/-- Labels of three separately offered words in a single fixed family. -/
inductive Ending where
  | kept | oneKnock | threeKnocks
  deriving DecidableEq

def afterB (w : Offer) (s : Room) := controlEnd (w.append (nativeWord 0)) (after 0 s) 3

def history (q : Offer) (s : Room) : Ending → Offer
  | .kept => q.append (leftNext s)
  | .oneKnock => (q.append (rightNext s)).append (turns 1)
  | .threeKnocks => (q.append (rightNext s)).append (turns 3)

def finish (s : Room) : Ending → Room
  | .kept => landed (opposite s) 0 (atControl (after 0 s) 3)
  | .oneKnock => resetTo 1 (landed s 2 (atControl (after 0 s) 3))
  | .threeKnocks => resetTo 3 (landed s 2 (atControl (after 0 s) 3))

noncomputable def firstReading : Ending → ℝ
  | .kept => 1/2
  | .oneKnock => 0
  | .threeKnocks => 1

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

def guards (s : Room) : WordFrom Fr gTwo :=
  ⟨gTwo,(ask (after 0 s)).append (ask (opposite (after 0 s)))⟩

def coarseLabel : Ending → Bool
  | .kept => true
  | .oneKnock | .threeKnocks => false

end Astra.RecordRefinement316

namespace Astra.Apparatus316
open APFOne APFPaper1.Continuation
open Seeker.Dispatch (Room)
open Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233
open Seeker.Frame194 (exchangeRoom exchangeWord swapCtx)
open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316
open Seeker.Reuse116 (remaining)
open Seeker.Families090 (cellTest90)
open APFSib.TheFarEndAtTheEnds APFSib.TheFarEndOnTallies APFSib.K2Readout
open Astra.RecordRefinement316
variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

/-- One unconditional exchange followed by the original copy. -/
def coarseWord : Offer := exchangeWord.append (turns 0)

def coarseRoom (z : Room) := twins (exchangeRoom z)

/-- Three fixed branch words, each a sequence of two positive native reads. -/
def references (s : Room) : Ending → Room × Room
  | .kept => (after 0 s, opposite (after 0 s))
  | .oneKnock => (s,opposite (after 0 s))
  | .threeKnocks => (s,after 0 s)

def outcomeWord (s : Room) (j : Ending) : Offer :=
  (ask (references s j).1).append (ask (references s j).2)

def incoming (s : Room) : Ending → Offer
  | .kept => leftNext s
  | .oneKnock => (rightNext s).append (turns 1)
  | .threeKnocks => (rightNext s).append (turns 3)

end Astra.Apparatus316
