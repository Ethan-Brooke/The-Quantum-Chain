/-
APF Foundation Ledger — private research, Seeker 202
name: APFSeeker_TheRepetitionOfTheSameTwoPaidProjectionsAtTheSixthAddress
title: A native repeat of the preparation and the reported joint number for each finite repetition
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 201, original tied grid, pair writers and Sib's two-member relay.
statement: A native repeat of the preparation and the reported joint number for each finite repetition. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_serving_word_reaches_both_families_and_one_complete_future_after_the_common_making
import Theorems.Thm_APFSeeker_no_later_grid_row_is_one_raw_sign_room_after_the_exact_original_write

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

def renew : Word Fr gTwo gTwo := (fifthWay.append verifyFifth).append (.single (writer hub))
def stage : ℕ → Word Fr gTwo gTwo
  | 0 => reload
  | n+1 => (stage n).append renew
def passage (b : Bool) := ((branch b).append pairReads).append makeLap
def history (n : ℕ) (b : Bool) := (stage n).append (passage b)
def gain (n : ℕ) : ℤ × ℤ := ((4 : ℤ)^n,0)
noncomputable def finalRoom (n : ℕ) := CornerScalar.state (gain n) common
noncomputable def arriving (n : ℕ) (b : Bool) := CornerScalar.state (gain n) (flank b)
noncomputable def value (n : ℕ) (b : Bool) :=
  (CornerScalar.state (gain n) (meet b)).1.2 hub middle
def pairOf (n : ℕ) (b : Bool) := members (CornerScalar.field (gain n) (field b))

end Seeker.Shared202
