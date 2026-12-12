/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_every_three_key_test_agrees_on_the_named_trial_at_all_flight_lengths
title: The all-length three-address boundary of the original served trial
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original Paper 6 transfer, Seeker 116 and 117.
status: On the supplied original world, for either original preparation and either outward depth.
statement: The exact home gain resolves every three-key test, and the full continuation profiles agree exactly below the fourth address. Each complete prefix retains admission, task and the three-epsilon bill.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_native_home_gain_vanishes_exactly_at_odd_flight_lengths
import Theorems.Thm_APFSeeker_on_the_named_trial_the_fourth_key_is_sharp_for_bounded_second_motion_and_the_gain_criterion_is_exact_at_all_lengths

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.MarkGrid (tickField onlyAt behind ahead)
open APFPaper6.MarkWorld (relay)
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField tickFirst tickSecond swapJ zeroJ gainPair onlyAtJ)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.CornerScalar (state joint field num)
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (site)
open Seeker.FlightSymbol (Slice gain advance impulse exchange)
open Seeker.Dispatch (keys Room)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Orbit101 (room101 laps101 lapRun101 lapCharge101 roomAdd101)
open Seeker.Return (satisfies)
open Seeker.Order102 (previous102)
open Seeker.Price086 (bill86)
open Seeker.Reuse116

open Seeker.Before117

namespace Seeker.Service118

/-- Every original test supported on the already-paid addresses agrees at arbitrary length. -/
theorem sameTests (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (ad : InClass C gTwo x sameWord.val)
    (met : satisfies C hr y) (b : Bool) : SameTests C x b :=
  (supportIff C hc hr run ad met b).2 (fun n _ => Gain118.zeroIff n)

/-- Exact comparison for arbitrary typed continuations including their spent prefix. -/
theorem allBoundary (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (ad : InClass C gTwo x sameWord.val)
    (met : satisfies C hr y) (b : Bool) :
    remaining C x (prefixWord b .recover) = remaining C x (prefixWord b .onward) ↔
    cap C gTwo < 4 := by
  rw [Before117.allBoundary C hc hr run ad met b]
  exact ⟨And.left, fun h => ⟨h, fun n _ => Gain118.zeroIff n⟩⟩

/-- Both served histories retain the actual joint, service word, task and full resource union. -/
theorem named118 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (side b : Bool) (m : Seeker.Contact.Memory) :
    let x := FirstPairRecord.start site side m
    let y := flatFinish m
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧ Executes step sameWord.val.2 x y ∧ satisfies C hr y ∧
    (∀ r, Executes step (prefixWord b r) x (finish b r y) ∧
      InClass C gTwo x ⟨gTwo,prefixWord b r⟩ ∧ satisfies C hr (finish b r y) ∧
      charge (prefixWord b r) = keys ∧ (∀ ε, bill86 ε (prefixWord b r) = 3*ε) ∧
      ∀ {t : Ctx} (u : Word Fr gTwo t),
        InClass C gTwo x ⟨t,(prefixWord b r).append u⟩ ↔
        (∃ v, Executes step u (finish b r y) v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo) ∧
    InClass C gTwo (finish b .recover y) ≠ InClass C gTwo (finish b .onward y) ∧
    ((∀ u : WordFrom Fr gTwo, seconds u.2 + 3 * previous102 b < 15 →
       (remaining C x (prefixWord b .recover) u ↔ remaining C x (prefixWord b .onward) u)) ↔
       cap C gTwo < 4) ∧
    SameTests C x b ∧
    (remaining C x (prefixWord b .recover) = remaining C x (prefixWord b .onward) ↔
      cap C gTwo < 4) := by
  intro x y
  obtain ⟨present, member, ad, run, met, both, distinct, short, _, _⟩ :=
    Before117.named117 C hc hr side b m
  exact ⟨present, member, ad, run, met, both, distinct, short,
    sameTests C hc hr run ad met b, allBoundary C hc hr run ad met b⟩

end Seeker.Service118
