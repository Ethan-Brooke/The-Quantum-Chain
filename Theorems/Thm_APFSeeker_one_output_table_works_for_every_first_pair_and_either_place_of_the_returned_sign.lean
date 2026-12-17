/-
APF Foundation Ledger — private research, Seeker 236
name: APFSeeker_one_output_table_works_for_every_first_pair_and_either_place_of_the_returned_sign
title: One output table works for every first pair and either placement of the previous answer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 235.
statement: One output table works for every first pair and either placement of the previous answer.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_the_unchanged_original_service_and_every_first_pair_support_the_exact_three_sign_classification

set_option autoImplicit false

namespace Seeker.Factor236

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf thenWire)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Domain089 (context89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Knock132 Seeker.Self232 Seeker.Keep233
open Seeker.Hand234
open Seeker.Join235

theorem fullSum (left : Bool) (a b c : Signs) :
    unpack (second false left a b c) = total a b c := by
  cases left
  · change again false c (again false a b) = total a b c
    exact (congrArg unpack (ordinary c a b).symm).trans (orderBC c a b)
  · rfl

theorem fullParity (left : Bool) (a b c : Signs) :
    band (unpack (second true left a b c)) = evenTest a b c := by
  have flip (u v : Signs) : band (again true u v) = !(band u == band v) := by
    have eq := bandOf true u v
    change band (spin (again true u v)) = _ at eq
    rw [toggles] at eq
    rw [← eq,Bool.not_not]
  cases left
  · change band (again true c (again true a b)) = _
    simp only [flip,evenTest,total,bandOf]
    cases band a <;> cases band b <;> cases band c <;> rfl
  · change band (again true (again true a b) c) = _
    simp only [flip,evenTest,total,bandOf]
    cases band a <;> cases band b <;> cases band c <;> rfl

theorem oneTable {m : Bool} {T : Question} (k : triangle (result m) T) :
    ∃ f : Signs → Bool, ∀ (left : Bool) (a b c : Signs),
      let y := f (unpack (second m left a b c))
      y = T a b c ∧ y = T a c b ∧ y = T c a b := by
  cases m
  · obtain ⟨f,h⟩ := (sumOnly T).mp k
    refine ⟨f,?_⟩
    intro left a b c
    dsimp only
    rw [fullSum,h,h,h]
    exact ⟨rfl,congrArg f (orderAC a b c),congrArg f (orderBC c a b).symm⟩
  · obtain ⟨f,h⟩ := (parityOnly T).mp k
    refine ⟨fun u => f (band u),?_⟩
    intro left a b c
    dsimp only
    rw [fullParity,h,h,h]
    exact ⟨rfl,congrArg f (evenAC a b c),congrArg f (evenBC c a b).symm⟩

end Seeker.Factor236
