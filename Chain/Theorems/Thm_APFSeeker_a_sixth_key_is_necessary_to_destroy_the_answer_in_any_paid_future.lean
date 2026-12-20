/-
APF Foundation Ledger — private research, Seeker 274
name: APFSeeker_a_sixth_key_is_necessary_to_destroy_the_answer_in_any_paid_future
title: Every executed continuation using at most five keys retains the asymmetric answer in every context
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272 and Choice273.
statement: Every executed continuation using at most five keys retains the asymmetric answer in every context. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_other_request_uses_one_more_key_and_each_request_has_a_native_read
import Theorems.Thm_APFSeeker_the_separating_contact_is_already_present_before_the_common_filter_and_service

set_option autoImplicit false

namespace Seeker.Request274

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open APFOne.FieldContinuation (Tree answer terminal)
open Seeker.Source241 (written)
open Seeker.Fork240 (ready history)
open Seeker.Arrival255 (src)
open Seeker.Past245 (W)
open Seeker.Witness271 (four slot back inlet carry crossed lower low)
open Seeker.Fork240 (hops joined both endRoom finish close takeSide after first singleTest
  test readBoth entry check pos keeps readIff firstRun keptTask notPair freeHops)
open Seeker.Home263 (start toStart)
open Seeker.Home263 (outputField)
open Seeker.Raw267 (reference)
open Seeker.Contact272 (front atFirst atSecond checkTwo firstDone)
open Seeker.Choice273 (parallelRead parallelMake parallelTest parallelKey backHome returnFlight)
open APFPaper6.TwoWays (Joint2)
open Seeker.FieldLap130 (lap afterLap)
open Seeker.TickOrbit101 (tick clock)

theorem sixth (b i : Bool) (ne : i ≠ b) (u : Finset (Rec gTwo))
    (h : Sum.inl (bit i) ∈ u) : 6 ≤ calibration gTwo (paid b ∪ u) := by
  have sub : unionKeys b i ⊆ paid b ∪ u :=
    Finset.insert_subset (Finset.mem_union_right _ h) Finset.subset_union_left
  have six := price b i
  rw [size,if_neg ne] at six
  rw [← six]
  change ((unionKeys b i).card : NNReal) ≤ ((paid b ∪ u).card : NNReal)
  exact_mod_cast Finset.card_le_card sub

theorem retained (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (b : Bool)
    {g : Ctx} (v : Word Fr gTwo g) (z : St g)
    (run : Executes step ((service m b).append v) (src m) z)
    (limit : calibration gTwo (charge ((service m b).append v)) < 6) (i : Bool) :
    z.1.1 (bit i) = true ↔ i = b := by
  have e := (Start256.splitAfter (prefixRun C hc hr m b).1 v z).mp run
  rw [First224.bookLaw _ e,(recorded C hc hr m b i).2]
  rw [charge_append,exactPay C hc hr] at limit
  exact or_iff_left_of_imp (fun h => by
    by_contra ne
    exact (not_le.mpr limit) (sixth b i ne (charge v) h))

theorem underCap (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (b : Bool) (small : cap C gTwo < 6) {g : Ctx} (v : Word Fr gTwo g)
    (ok : InClass C gTwo (src m) ⟨g,(service m b).append v⟩) (z : St g)
    (run : Executes step v (served m b) z) (i : Bool) :
    z.1.1 (bit i) = true ↔ i = b :=
  retained C hc hr m b v z ((Start256.splitAfter (prefixRun C hc hr m b).1 v z).mpr run)
    (lt_of_le_of_lt ok.2 small) i

end Seeker.Request274
