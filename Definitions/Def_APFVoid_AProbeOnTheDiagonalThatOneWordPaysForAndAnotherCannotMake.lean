/-
name: APFVoid_AProbeOnTheDiagonalThatOneWordPaysForAndAnotherCannotMake
title: A probe on the diagonal that one word pays for and another cannot make
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 054, what the 096 reference can still tell once two families are one form (Closet void/forms-096), 23 December 2026, 21:15. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: atDiagonal, agree. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_ARowWithEachThingBesideASideOfItsOwnWhenItIsItsOwnReverseAndTwoFamiliesAsOneForm
import Definitions.Def_APFVoid_AnOrderOfTriesThatFitsTwoFamiliesAndAnAdvanceByWhichOneSignedCountIsOneFuture
import Definitions.Def_APFVoid_AProbeWithItsAnswerTheEdgeOfTheReferenceAfterAWordAndAWordThatLeavesNoDifference
import Theorems.Thm_APFBuilder_With_each_mark_by_a_side_of_its_own_and_sides_unnamed_two_families_are_one_form_exactly_when_all_questions_are_paid_alike_so_one_drawing_one_number_and_the_grid_follow
import Theorems.Thm_APFVoid_One_comparison_of_nothing_with_a_turned_pair_at_four_epsilon_settles_that_a_vacancy_advances_once_and_then_families_of_one_signed_count_have_the_same_futures_on_096
import Theorems.Thm_APFVoid_Epsilon_times_the_reading_on_096_is_what_each_question_that_may_be_asked_is_paid_and_at_four_epsilon_the_unreduced_histories_tell_the_size_of_a_family_as_well
import Theorems.Thm_APFVoid_A_word_on_the_three_paid_keys_back_to_the_context_makes_two_histories_of_unlike_length_alike_at_four_epsilon_exactly_when_it_writes_the_grid_and_then_all_are_alike

set_option autoImplicit false

noncomputable section

namespace Astra.Rim054

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W kept)

open Divide047 (point)

open JointReading096 (Family grid finalRoom measured unit)

open JointFlight096 (Slot laps)

open LiveRounds096 (three four)

open NativeGuard096 (data)

open TwoInputs096 (Phase Pair lamp)

open Banks096 (onBoth held)

open SameStop096 (Ends)

open APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.K2Readout APFSib.K1OnNRings APFSib.K1FromTheTable

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

open APFBuilder.Derived661 APFBuilder.Derived662

open APFOccupant.RingWords APFOccupant.RingWordsSpread

open APFBuilder.FamiliesAsForms LawsOfForm

open Width053 (ref sig ends)

open Exchange053 (word)

open Line096 (Try)

open Test053 (fits)

open LevelTrial096 (portsOf)

open Leak052 (test price reveals)

open RouteRim096 (level diagonal)

def atDiagonal (u v : W) (n : ℕ) :=
  let a := diagonal n
  ∃ b, (charge (test u a b)).card=4 ∧ (charge (test v a b)).card=4 ∧
    ∀ C, (InClass C gTwo source ⟨gTwo,test u a b⟩ ↔ 4≤cap C gTwo) ∧
      ¬InClass C gTwo source ⟨gTwo,test v a b⟩

def agree (u v : W) := ∀ a b,
    InClass 2 gTwo source ⟨gTwo,test u a b⟩ ↔ InClass 2 gTwo source ⟨gTwo,test v a b⟩

variable {u v : List Try} (e : fits [] [0] u) (p : fits [0,2] [0] v)

include e p

end Astra.Rim054
