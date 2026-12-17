/-
APF Foundation Ledger — private research, Seeker 245
name: APFSeeker_the_first_ring_can_feed_both_places_before_the_two_native_knocks_with_no_extra_key
title: The fixed existing marks wire copies the first place and both native knocks execute on its output
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242, Raw243 and Loader244.
statement: The fixed existing marks wire copies the first place and both native knocks execute on its output. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_OneFixedFanoutFromTheFirstHeldRingBeforeTheOriginalWriter
import Theorems.Thm_APFSeeker_the_coupled_step_turns_the_field_with_both_held_rings_on_the_two_original_keys

set_option autoImplicit false

namespace Seeker.Past245

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.RingTest (D J rev readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFMark.Inside (signZ twoModulators)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242 Seeker.Raw243
open APFPaper6.MarkWorld (SideOpen relay)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFPaper6.TwoWaysGrid (swapJ openSecondAt madeF madePairF)
open APFOne.CornerScalar (field joint num)
open Seeker.Coupling (height)
open Seeker.Loader244 (inlet demand light full)
open Seeker.Knock132 (afterMem nativeWord after)

open APFMark.Inside (firstOf secondOf runWire)

theorem copied (m : Memory) :
    firstOf (runWire twoModulators.dims sharedWire m) = firstOf m ∧
    secondOf (runWire twoModulators.dims sharedWire m) = firstOf m := by
  constructor <;> refine Prod.ext rfl ?_ <;> funext i <;> change Fin 9 at i <;>
    fin_cases i <;> rfl

theorem duplicate (t : Room) (j : Fin 2) :
    context89 (sharedAt t).2 j = context89 t.2 0 := by
  have a := copied t.2
  change context89 (runWire twoModulators.dims sharedWire t.2) j = _
  unfold context89
  rw [a.1,a.2]
  fin_cases j <;> rfl

end Seeker.Past245
