/-
name: APFVoid_a_yes_or_no_of_the_exchange_blind_delivery_that_crosses_on_more_than_twenty_four_of_the_thirty_two_knocks_or_on_five_named_ones_crosses_on_all
title: A yes or no of the exchange-blind delivery that crosses on more than twenty-four of the thirty-two knocks, or on five named ones, crosses on all
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. fullDeck: the thirty-two are the sixteen settings, each with a knock of either member.
 2. coverage: the number that cross is 0, 8, 16, 24 or 32, and it is 32 exactly when five named knocks of the first member cross.
 3. certify: then it does not tell the middle histories apart, and every knock crosses it.
 4. sharp: a control with 24 tells them apart.
note: A count on the sixteen settings. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheThirtyTwoKnocksTheSixReadingsAndHowManyCross
import Theorems.Thm_APFVoid_two_controls_a_bit_held_along_two_knocks_and_a_bit_held_from_one_start_along_one_tell_the_middle_histories_apart_on_the_original_trial
import Theorems.Thm_APFVoid_the_only_yes_or_no_of_the_exchange_blind_delivery_that_crosses_on_one_knock_at_every_start_is_which_axis_is_lit_one_way_or_the_other
import Definitions.Def_APFVoid_TheDiagonalBitAFixedScreenAndABitHeldOnTheRoomWithTheBookingAsItsOneRecord
import Definitions.Def_APFVoid_WhichOfTheTwoAxesHasTheLitHeading

set_option autoImplicit false

namespace Astra.Interactions316

open Astra.CommonRead316 Astra.HeldCross316

open Astra.ExchangeMates316 (leftSign rightSign)

open Seeker.Keep233 (Signs)

theorem fullDeck : trials.Nodup ∧ trials.length = 32 ∧ ∀ t : Trial, t ∈ trials := by decide

private theorem represent : ∀ a : Setting, key (representatives (vertex a)) = key a := by decide

private theorem table (f : Fin 6 → Bool) :
    let all := (trials.map edge).filter (changes f)
    let named := (five.map edge).all (changes f)
    (all.length ∈ ([0,8,16,24,32] : List ℕ)) ∧ (named = true ↔ all.length = 32) := by
  have deck : trials.map edge = [
    (2,1),(2,1),(0,3),(0,2),(1,4),(1,5),(5,0),(5,0),
    (0,2),(0,3),(4,0),(4,0),(3,1),(3,1),(1,5),(1,4),
    (1,5),(1,4),(3,1),(3,1),(4,0),(4,0),(0,2),(0,3),
    (5,0),(5,0),(1,4),(1,5),(0,3),(0,2),(2,1),(2,1)] := by decide
  have chosen : five.map edge = [(2,1),(3,1),(4,0),(5,0),(0,3)] := by decide
  dsimp only
  rw [deck,chosen]
  have e : f = ![f 0,f 1,f 2,f 3,f 4,f 5] := by funext j; fin_cases j <;> rfl
  rw [e]
  generalize f 0 = a
  generalize f 1 = b
  generalize f 2 = c
  generalize f 3 = d
  generalize f 4 = g
  generalize f 5 = h
  cases a <;> cases b <;> cases c <;> cases d <;> cases g <;> cases h <;> decide

theorem coverage (F : Setting → Bool) (obs : OnDelivery F) :
    count F ∈ ([0,8,16,24,32] : List ℕ) ∧ (five.all (flips F) = true ↔ count F = 32) := by
  let f := F ∘ representatives
  have on (a : Setting) : f (vertex a) = F a := obs _ _ (represent a)
  have change : changes f ∘ edge = flips F := by
    funext t
    exact congrArg₂ (fun u v : Bool => u != v) (on _) (on _)
  have e := table f
  simpa only [List.filter_map, List.length_map, List.all_map,change,count] using e

theorem everyFlip (F : Setting → Bool) : count F = 32 ↔ ∀ a i, F (move i a) = !F a := by
  rw [count,← fullDeck.2.1,List.length_filter_eq_length_iff]
  constructor
  · intro h a i
    have d := h (a,i) (fullDeck.2.2 _)
    change (F a != F (move i a)) = true at d
    cases h₀ : F a <;> cases h₁ : F (move i a) <;> simp_all
  · intro h t _
    simp [flips,h]

/-- The numerical certificate requires distinct preparation/member comparisons.
    The five named comparisons need no count threshold. -/
theorem certify (F : Setting → Bool) (obs : OnDelivery F)
    (e : 24 < count F ∨ five.all (flips F) = true) :
    F east = F west ∧ ∀ a i, F (move i a) = !F a := by
  obtain ⟨options,named⟩ := coverage F obs
  have full : count F = 32 := by
    rcases e with many|pass
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at options
      omega
    · exact named.mp pass
  have all := (everyFlip F).mp full
  have meet := obs _ _ (nextMeet east west middle.1 middle.2 false false)
  rw [all,all] at meet
  exact ⟨by simpa using congrArg Bool.not meet,all⟩

theorem sharp : OnDelivery rival ∧ count rival = 24 ∧ rival east ≠ rival west ∧
    count axisBit = 32 ∧ axisBit east = axisBit west := by
  unfold OnDelivery
  decide

end Astra.Interactions316
