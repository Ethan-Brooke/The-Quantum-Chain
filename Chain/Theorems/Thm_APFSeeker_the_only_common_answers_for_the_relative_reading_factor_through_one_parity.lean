/-
APF Foundation Ledger — private research, Seeker 236
name: APFSeeker_the_only_common_answers_for_the_relative_reading_factor_through_one_parity
title: The common questions of the relative recording are exactly functions of one parity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 235.
statement: The common questions of the relative recording are exactly functions of one parity.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_a_common_test_seeing_one_half_turn_forces_a_change_by_a_cycle_of_three_pairs
import Theorems.Thm_APFSeeker_the_sign_returned_by_either_recorder_has_a_representative_with_the_second_input_at_rest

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

theorem evenAB (m : Bool) : ties (result m) evenTest := by
  intro a b d e c h
  rw [← bandThree m,← bandThree m d e c,equalCode h]

theorem evenAC (a b c : Signs) : evenTest a b c = evenTest a c b := by
  simp only [evenTest,total,bandOf]
  cases band a <;> cases band b <;> cases band c <;> rfl

theorem evenBC (a b c : Signs) : evenTest a b c = evenTest b c a := by
  simp only [evenTest,total,bandOf]
  cases band a <;> cases band b <;> cases band c <;> rfl

theorem anyEven (m : Bool) : triangle (result m) evenTest := by
  refine ⟨evenAB m,?_,?_⟩
  · intro a b d e c h
    exact (evenAC a c b).trans ((evenAB m _ _ _ _ c h).trans (evenAC d e c))
  · intro a b d e c h
    exact (evenBC c a b).trans ((evenAB m _ _ _ _ c h).trans (evenBC c d e).symm)

theorem afterMap {m : Bool} {T : Question} (k : triangle (result m) T)
    (f : Bool → Bool) : triangle (result m) (fun a b c => f (T a b c)) :=
  ⟨fun _ _ _ _ c e => congrArg f (k.1 _ _ _ _ c e),
   fun _ _ _ _ c e => congrArg f (k.2.1 _ _ _ _ c e),
   fun _ _ _ _ c e => congrArg f (k.2.2 _ _ _ _ c e)⟩

theorem representative (u : Signs) :
    let b := if band u then origin else spin origin
    u = b ∨ u = spin (spin b) := by
  rcases u with ⟨i,j⟩
  cases i <;> cases j <;> decide

theorem parityOnly (T : Question) :
    triangle (result true) T ↔ ∃ f : Bool → Bool, ∀ a b c, T a b c = f (evenTest a b c) := by
  constructor
  · intro k
    refine ⟨fun b => T (if b then origin else spin origin) origin origin,?_⟩
    intro a b c
    rw [atOrigin k a b c,← bandThree true]
    let u := reducePair true (reducePair true a b) c
    let r := if band u then origin else spin origin
    change T u origin origin = T r origin origin
    rcases representative u with e|e
    · exact congrArg (fun v => T v origin origin) e
    · exact (congrArg (fun v => T v origin origin) e).trans
        (around differenceStays k r origin origin)
  · rintro ⟨f,k⟩
    have e : T = fun a b c => f (evenTest a b c) := funext fun a => funext fun b => funext (k a b)
    rw [e]
    exact afterMap (anyEven true) f

end Seeker.Factor236
