/-
APF Foundation Ledger — private research, Seeker 265
name: APFSeeker_SummingTwoFieldsAtACommonNativeWord
title: Add fields on the same native word and compare the availability of all its prefixes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Fork240, Source242, Home263 and Order264.
statement: Add fields on the same native word and compare the availability of all its prefixes. Supplied original world and source. The source and the two approach lengths are given.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_ways_can_advance_from_the_only_occupied_pair_with_the_same_kept_data
import Theorems.Thm_APFSeeker_every_continuation_on_the_original_three_keys_admits_the_reflected_start_exactly_as_often
import Theorems.Thm_APFSeeker_the_two_reversed_factors_have_identical_continuations_under_every_typed_native_word
import Theorems.Thm_APFSeeker_the_zero_pattern_for_even_and_odd_returns_is_equivalent_to_agreement_of_every_three_key_test
import Theorems.Thm_APFSeeker_two_flights_and_the_home_writer_return_each_successful_original_finish_up_to_its_nonzero_gain

set_option autoImplicit false

namespace Seeker.Next265

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)

/-- Mathematical comparison only. Keep the left book and marks. -/
def plus {g : Ctx} (x y : St g) : St g := ((x.1.1,addField x.1.2 y.1.2),x.2)

def can {g h : Ctx} (w : Word Fr g h) (x : St g) := ∃ z, Executes step w x z

def sameOn {g : Ctx} (s : Finset (Rec gTwo)) (x y : St g) :=
  ∀ {h : Ctx} (w : Word Fr g h), charge w ⊆ s → (can w x ↔ can w y)

def kept {g : Ctx} (x y : St g) := x.1.1 = y.1.1 ∧ x.2 = y.2

noncomputable def finish (m : Memory) (t : Bool) : Room := ready (start m t false)

def flip (y : Room) : Room := ((y.1.1,Fork240.reflect 0 y.1.2),y.2)

noncomputable def paid (C : NNReal) (m : Memory) (i t : Bool)
    {g : Ctx} (w : Word Fr gTwo g) : Prop :=
  InClass C gTwo (src m) ⟨g,(cornerPath m i t).append w⟩

def copies : ℕ → Word Fr gTwo gTwo
  | 0 => .nil _
  | n+1 => (copies n).append Coupling.trial

end Seeker.Next265
