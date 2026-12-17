/-
APF Foundation Ledger — private research, Seeker 200
name: APFSeeker_TheOriginalHomeEntriesGainedFromAnArbitraryGridBook
title: The clock zero homes newly acquired over a given starting book
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 199 and 145, the original pair book, native clocks and word grammar, APFOne.OneParity.
statement: The clock zero homes newly acquired over a given starting book. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_executed_word_preserves_the_two_spatial_clocks_and_the_recorded_pair_addresses

set_option autoImplicit false

namespace Seeker.Clock200

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)

/-- Previously presented records carry no assertion about their production. -/
def covered (old : TiedGrid.Rc → Bool) (x : TiedGrid.St) (ok : V3 → Prop) : Prop :=
  ∀ p, x.1 (pairKey p) = true → old (pairKey p) = true ∨ ok p

def progress (old : TiedGrid.Rc → Bool) (c : GCtx) (x : TiedGrid.St) : Prop :=
  covered old x (fun _ => False) ∨ ∃ o, support o c x.2 ∧ covered old x (layer o 0)

end Seeker.Clock200
