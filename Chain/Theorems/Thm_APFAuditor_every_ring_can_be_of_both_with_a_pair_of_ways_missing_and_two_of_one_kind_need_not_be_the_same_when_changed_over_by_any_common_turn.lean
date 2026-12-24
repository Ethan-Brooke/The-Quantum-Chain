/-
name: APFAuditor_every_ring_can_be_of_both_with_a_pair_of_ways_missing_and_two_of_one_kind_need_not_be_the_same_when_changed_over_by_any_common_turn
title: Every ring can be of both with a pair of ways missing, and two of one kind need not be the same when changed over, by any common turn
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 298 and 298A, Closet branches auditor/298-41cfc28f and auditor/298A-8243ddd0, 23 December 2026, on Sib 667 and 668 and builder 642 to 644; research, carried under record 196. Definitions are placed
 apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 On Sib's own places.
 1. incidence: four rings set once at each pair of ways, and four set twice at two of them: both meet "each ring is a way of everything there", both steps are one act in each, the margins agree, and one pair is missing.
 2. sameType: one product of two rings of one kind, at different ways. To change the names changes the roles, and no common turn makes the two readings the same.
 3. correspondence: a rule for two given rings can answer the one's knock and not the other's.
note: So that every source ring of the one is paired once with every one of the other is a further provision. And that two of one kind are the same changed over up to a common turn is a further restriction, which the records on the
 raw unit do not impose. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_FourRingsSetOnceAtEachPairOfWaysOrTwiceAtTwoOfThemAndOneProductAtDifferentWays
import Theorems.Thm_APFSib_two_alike_at_one_place_hold_what_is_the_same_changed_over_or_the_reverse_and_no_third_so_of_four_numbers_they_hold_three_or_one_and_to_act_on_one_alone_tells_them_apart
import Definitions.Def_APFSib_WhatTwoWithTheSameWaysHoldAndTheTwoChangedOver

set_option autoImplicit false

namespace APFAuditor.Roles298

open APFSib.Proposition APFSib.TwoAlike

theorem incidence :
    repeated.EachRingIsAWayOfEverything ∧ full.EachRingIsAWayOfEverything ∧
    (∀ x, repeated.step 0 x = repeated.step 1 x) ∧
    (∀ t (i : W), (Finset.univ.filter (fun r => repeated.at_ r t = some i)).card =
      (Finset.univ.filter (fun r => full.at_ r t = some i)).card) ∧
    repeated.reads start 0 1 = 0 ∧ full.reads start 0 1 = 1 := by
  have e : repeated.EachRingIsAWayOfEverything := fun _ _ => rfl
  exact ⟨e,fun r t => by fin_cases t <;> rfl,
    fun x => (a_step_of_either_is_one_act repeated e 0 1 x).1,by decide,by decide,by decide⟩

theorem sameType :
    one.EachRingIsAWayOfEverything ∧
    (∀ F, ForBoth F → (fun p : Unit × Unit => F (start p.1) (start p.2)) = start) ∧
    (changedOver one).reads start = over (one.reads start) ∧
    (∀ q, over (one.reads start) ≠ fun i j => num q * one.reads start i j) := by
  refine ⟨fun r t => by fin_cases t <;> rfl,
    fun _ h => funext fun _ => h.start, changed_over_only_names_change one start, ?_⟩
  intro q h
  have bad := congrFun (congrFun h 1) 0
  have yes : over (one.reads start) 1 0 = 1 := by decide
  have no : one.reads start 1 0 = 0 := by decide
  rw [yes,no,mul_zero] at bad
  exact one_ne_zero bad

/-- B gives the output response in Place.step. It places no condition on
a proposed function of two separately given inputs until the steps are tied. -/
theorem correspondence :
    ∃ F : Bool × Bool → Bool × Bool → Bool × Bool,
      F (false,false) (false,false) = (false,false) ∧
      (∀ a b, F (knock a) b = knock (F a b)) ∧
      ¬ (∀ a b, F a (knock b) = knock (F a b)) := by
  refine ⟨fun a _ => a,rfl,fun _ _ => rfl,?_⟩
  intro h
  exact absurd (h (false,false) (false,false)) (by decide)

end APFAuditor.Roles298
