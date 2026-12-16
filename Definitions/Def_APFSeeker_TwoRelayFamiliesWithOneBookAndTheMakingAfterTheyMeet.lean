/-
APF Foundation Ledger — private research, Seeker 202
name: APFSeeker_TwoRelayFamiliesWithOneBookAndTheMakingAfterTheyMeet
title: Two arrivals from the same loaded book, a common joining tick and a choice to read or make the same address
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 201, original tied grid, pair writers and Sib's two-member relay.
statement: Two arrivals from the same loaded book, a common joining tick and a choice to read or make the same address. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_equal_midpoint_pair_retains_an_actual_read_of_the_difference_and_the_whole_cost

set_option autoImplicit false

namespace Seeker.Shared202

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (gainPair madePairF)
open Seeker.Clock200 Seeker.Flanks201

open APFPaper6.TwoWaysGrid (madeF)

def reload : Word Fr gTwo gTwo := otherWord.append (.single (writer hub))
def again := seed (atom (-32) 0 0 0)
noncomputable def ready := carry other again

def branch (b : Bool) : Word Fr gTwo gTwo :=
  if b then fifthWay else Coupling.motion.append (.cons (writer hub) Coupling.three)

def field (b : Bool) : JField :=
  if b then right (tickSecond 0 (madeF false fifthPlace false (move 5 again)))
  else right (madePairF hub false (move 6 again))

noncomputable def flank (b : Bool) := carry other (field b)
def pre (b : Bool) := (reload.append (branch b)).append pairReads
noncomputable def meet (b : Bool) : St afterOne :=
  ((other.1.1,tickSecond 1 (field b)),other.2)
def two (F : JField) := tickSecond 2 (tickSecond 1 F)
def gathered := onlyAtJ hub fifthPlace (atom 0 (-256) 0 0)
noncomputable def common := carry other (tickSecond 0 gathered)
noncomputable def readEnd (b : Bool) := carry other (right (field b))

def makeLap : Word Fr gTwo gTwo :=
  short.append (.cons (.grid _ (.mk (0,2) false fifthPlace false))
    (.cons (.grid _ (.rd (0,2) false fifthPlace false))
      (.single (.grid _ (.tick2 (0,2))))))
def together (b : Bool) := (pre b).append makeLap
def apart (b : Bool) := (pre b).append verifyFifth

end Seeker.Shared202
