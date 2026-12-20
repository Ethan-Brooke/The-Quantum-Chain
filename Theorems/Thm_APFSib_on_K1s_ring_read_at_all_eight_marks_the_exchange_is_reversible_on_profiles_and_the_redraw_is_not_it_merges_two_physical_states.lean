/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-19; not gated, not reviewed)
name: APFSib_on_K1s_ring_read_at_all_eight_marks_the_exchange_is_reversible_on_profiles_and_the_redraw_is_not_it_merges_two_physical_states
title: On K1's ring read at all eight marks, the exchange is reversible on profiles and the redraw is not: it merges
 two physical states
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-19 16:07, "Proceed", after "A a, B a" at 15:54. The light clock (Closet 9406cf5,
 pass 840) for the exchange and the redraw; the predictor packet (349236c, pass 837) for the 512 causal states.
status: theorems on supplied definitions.
statement: in words. K1's side and ring with its two moves, read at all eight marks; physical states are the
 causal states, by the general file's item 2.
 1. (the_exchange_respects_futures, the_exchange_merges_none) The exchange takes one future to one future and makes
    no two futures one.
 2. (the_exchange_is_reversible_on_profiles) On causal states it is its own inverse: reversible on profiles, the
    reading of Call B (a).
 3. (the_redraw_respects_futures) The redraw takes one future to one future (here each state is its own future).
 4. (the_redraw_merges_two_physical_states, the_redraw_is_not_reversible_on_profiles) It makes the futures of 150
    and 148 one, so it merges and has no inverse on profiles.
 5. (here_merging_none_is_reversal_on_profiles) On this ring the two conditions are one for any operation that
    respects futures, the 512 causal states being finitely many.
note: What it shows: Call A (a)'s check and Call B (a)'s reversal on K1's ring, in one statement each, with the exchange
 passing both and the redraw failing both. What it does not show: the original B06 service, its keys or bills; which
 word a held occupant runs. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AProfileOfFuturesAnOperationOnCausalStatesAndWhenItMergesNoneOrIsReversibleOnProfiles
import Theorems.Thm_APFSib_the_predictors_causal_states_are_B01s_physical_states_for_the_word_and_reading_profile_and_on_finitely_many_an_operation_merges_none_exactly_when_it_is_reversible_on_profiles
import Theorems.Thm_APFSib_on_K1s_ring_the_exchange_is_its_own_undoing_moves_with_both_moves_takes_each_rest_two_on_as_two_knocks_and_merges_no_futures_while_the_redraw_merges_150_and_148
import Theorems.Thm_APFSib_on_K1s_ring_there_are_512_states_and_read_at_all_eight_marks_each_is_its_own_causal_state

set_option autoImplicit false

namespace APFSib.Profiles

open APFSib.Predictor APFSib.E4Ring APFSib.LightClock

/-- 1. The exchange takes one future to one future. -/
theorem the_exchange_respects_futures : RespectsFutures move rawMarksAll exchange :=
  fun x y h => (the_exchange_merges_no_futures x y).2 h

/-- 1. It makes no two futures one. -/
theorem the_exchange_merges_none : MergesNone move rawMarksAll exchange the_exchange_respects_futures :=
  so_it_merges_none move rawMarksAll exchange _ (fun x y h => (the_exchange_merges_no_futures x y).1 h)

/-- 2. On causal states the exchange is its own inverse. -/
theorem the_exchange_is_reversible_on_profiles :
    ReversibleOnProfiles move rawMarksAll exchange the_exchange_respects_futures := by
  refine ⟨onCausal move rawMarksAll exchange the_exchange_respects_futures, ?_, ?_⟩ <;>
  · intro p
    induction p using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk _) (the_exchange_undoes_itself x)

/-- 3. The redraw takes one future to one future. -/
theorem the_redraw_respects_futures : RespectsFutures move rawMarksAll redraw := by
  intro x y h
  rw [(read_at_all_eight_marks_two_states_have_one_future_exactly_when_they_are_one x y).1 h]
  exact fun _ => rfl

/-- 4. It makes the futures of 150 and 148 one. -/
theorem the_redraw_merges_two_physical_states :
    Quotient.mk (futureSetoid move rawMarksAll) (ofCode 150) ≠ Quotient.mk (futureSetoid move rawMarksAll) (ofCode 148) ∧
      onCausal move rawMarksAll redraw the_redraw_respects_futures (Quotient.mk _ (ofCode 150)) =
        onCausal move rawMarksAll redraw the_redraw_respects_futures (Quotient.mk _ (ofCode 148)) := by
  obtain ⟨-, -, hne, h150, h148, -⟩ := the_redraw_merges_150_and_148
  refine ⟨fun e => hne (Quotient.exact e), ?_⟩
  show Quotient.mk _ (redraw (ofCode 150)) = Quotient.mk _ (redraw (ofCode 148))
  rw [h150, h148]

/-- 4. So the redraw merges, and has no inverse on profiles. -/
theorem the_redraw_is_not_reversible_on_profiles :
    ¬ MergesNone move rawMarksAll redraw the_redraw_respects_futures ∧
      ¬ ReversibleOnProfiles move rawMarksAll redraw the_redraw_respects_futures := by
  have hm : ¬ MergesNone move rawMarksAll redraw the_redraw_respects_futures :=
    fun hi => the_redraw_merges_two_physical_states.1 (hi the_redraw_merges_two_physical_states.2)
  exact ⟨hm, fun r => hm (reversible_on_profiles_merges_none _ _ _ _ r)⟩

/-- 5. On this ring merging none is reversal on profiles, for any operation that respects futures. -/
theorem here_merging_none_is_reversal_on_profiles (f : E4Ring.St → E4Ring.St) (h : RespectsFutures move rawMarksAll f) :
    MergesNone move rawMarksAll f h ↔ ReversibleOnProfiles move rawMarksAll f h :=
  on_finitely_many_futures_merging_none_is_reversal_on_profiles move rawMarksAll f h

end APFSib.Profiles
