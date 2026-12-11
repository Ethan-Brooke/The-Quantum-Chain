/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-06; not gated, not reviewed)
name: APFSib_from_a_state_that_is_not_settled_the_end_of_Spencer_Browns_ring_is_not_fixed_by_the_state_single_turns_reach_both_settled_states_and_the_step_all_at_once_never_settles_there
title: From a state that is not settled, the end of Spencer-Brown's ring is not fixed by the state. For the
 three pairs of such states on file, single turns reach both settled states from each, and the step all at
 once never settles
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-06 07:57 Pacific: "Unsettled states", to this
 seat's Next line: check whether its results of 5 December on states that are not settled hold in every
 order of settling. A direction; not a ruling.
 ON FILE, and read first. Record 115 (5 December 08:25), call 19: held is settled, and a step of the ring
 from a state that is not settled is outside the ruling of 18 November. So what follows changes no ruling
 and no reading of one.
 ON FILE, named and not changed. This seat's file of 28 November (APFSib, the ring's step keeps no record
 and erases): statement 1, one step all at once takes two states to one profile; statement 4, a knock does.
 This seat's file of 5 December 00:16 (APFSib.TheRingsStepWithTheOutputsListed): one step all at once
 takes two states that differ in the first output to two alike in every cell. The builder's port of the
 first to the context of two. Each is of the step taken on all eight markers at once, and each stands as
 typed.
 ON FILE, imported. The archive's eightStep and settle. This seat's file of this morning
 (APFSib.E4AsWritten): TurnsSome, one move in any order; from a settled state with the input crossed every
 order is the step's own run.
 Searched for and not found on file: any statement of the ring from a state that is not settled under an
 order other than all at once; that the step all at once never settles from these states.
status: PROVED, of the archive's eightStep and this seat's two definitions of a single turn.
statement: in words. A marker is unsettled where the step would turn it. A single turn turns one unsettled
 marker and leaves the rest.
 1. Where the step all at once comes to two states it flips between, it never settles.
 2. THE THREE PAIRS OF STATES ON FILE NEVER SETTLE UNDER THE STEP ALL AT ONCE.
 3. BY SINGLE TURNS, EACH STATE OF THE PAIR OF 5 DECEMBER REACHES BOTH SETTLED STATES AT ITS INPUT.
 4. The same for the pair of 28 November for one step.
 5. The same for the pair of 28 November for a knock, after its feed-back.
 6. SO FROM A STATE THAT IS NOT SETTLED THE END IS NOT FIXED BY THE STATE: there is an input, a state that
    is not settled and two settled states, not the same, that single turns both reach from it.
 7. A single turn is a move in any order, and so is the step all at once wherever anything is unsettled.
 8. The pair of 5 December is one single turn apart, at the first output; so whatever single turns reach
    from the one without that marker they reach from the one with it.
note: What it shows. For the states from which a step of the ring was found to merge two states into one,
 the merging is a fact of the step all at once. Under that step these states never settle. In the strictest
 other order, one marker at a time, each of them can end in either settled state, so which end it comes to
 is decided by the order and not by the state. Record 115 already puts such states outside the ruling of
 18 November; this is the circuit's own reason for it. WHAT IT DOES NOT SHOW. That every state that is not
 settled has two ends: a script counts 104 of the 512 pairs of input and state with one end in every order,
 the four settled ones and the sixteen stages of a knock among them; that count is not typed. That no run
 of single turns from these states goes on without end. Anything of the context's places, sides or records:
 this file is of the ring's eight markers alone. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFSib_OneMarkerOfSpencerBrownsRingTurnedAtATimeAndWhatSingleTurnsReach
import Definitions.Def_APFSib_E4OfLawsOfFormAsWrittenOnPage66CrossByCrossItsRenamingToTheDrawingOfPage67AndOneMoveInAnyOrder
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFSib.UnsettledStates

open LawsOfForm
open APFSib.SingleTurns
open APFSib.E4AsWritten (TurnsSome)

/-- **1. Where the step all at once comes to two states it flips between, it never settles.** -/
theorem where_the_step_all_at_once_comes_to_two_states_it_flips_between_it_never_settles {n : Nat}
    (step : Bool → (Fin n → Bool) → Fin n → Bool) (a : Bool) (s x y : Fin n → Bool) (m : Nat)
    (hx : settle step a m s = x) (hxy : step a x = y) (hyx : step a y = x) (hne : x ≠ y) :
    ∀ k, step a (settle step a (m + k) s) ≠ settle step a (m + k) s := by
  have key : ∀ k, settle step a (m + k) s = x ∨ settle step a (m + k) s = y := by
    intro k
    induction k with
    | zero => exact Or.inl hx
    | succ k ih =>
      rcases ih with h | h
      · right
        show step a (settle step a (m + k) s) = y
        rw [h, hxy]
      · left
        show step a (settle step a (m + k) s) = x
        rw [h, hyx]
  intro k
  rcases key k with h | h
  · rw [h, hxy]
    exact fun e => hne e.symm
  · rw [h, hyx]
    exact hne

/-- **2. The three pairs of states on file never settle under the step all at once.** The pair of 5 December
(input unmarked; markers 0 and 4 marked, and the same with marker 3). The pair of 28 November for one step
(input unmarked; marker 6 marked, and markers 5 and 6). The pair of 28 November for a knock, after its
feed-back (input marked; nothing marked, and marker 7 marked). At unmarked input each comes to the ring all
blank and all marked by turns; at marked input, to the ring all blank and one other state by turns. -/
theorem the_three_pairs_of_states_on_file_never_settle_under_the_step_all_at_once :
    (∀ k, eightStep false (settle eightStep false (2 + k) ![true, false, false, false, true, false, false, false]) ≠
        settle eightStep false (2 + k) ![true, false, false, false, true, false, false, false]) ∧
    (∀ k, eightStep false (settle eightStep false (2 + k) ![true, false, false, true, true, false, false, false]) ≠
        settle eightStep false (2 + k) ![true, false, false, true, true, false, false, false]) ∧
    (∀ k, eightStep false (settle eightStep false (4 + k) ![false, false, false, false, false, false, true, false]) ≠
        settle eightStep false (4 + k) ![false, false, false, false, false, false, true, false]) ∧
    (∀ k, eightStep false (settle eightStep false (4 + k) ![false, false, false, false, false, true, true, false]) ≠
        settle eightStep false (4 + k) ![false, false, false, false, false, true, true, false]) ∧
    (∀ k, eightStep true (settle eightStep true (0 + k) ![false, false, false, false, false, false, false, false]) ≠
        settle eightStep true (0 + k) ![false, false, false, false, false, false, false, false]) ∧
    (∀ k, eightStep true (settle eightStep true (2 + k) ![false, false, false, false, false, false, false, true]) ≠
        settle eightStep true (2 + k) ![false, false, false, false, false, false, false, true]) :=
  ⟨where_the_step_all_at_once_comes_to_two_states_it_flips_between_it_never_settles eightStep false
      ![true, false, false, false, true, false, false, false] ![false, false, false, false, false, false, false, false]
      ![true, true, true, true, true, true, true, true] 2 (by funext j; fin_cases j <;> rfl)
      (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
      (fun h => absurd (congrFun h 0) (by decide)),
   where_the_step_all_at_once_comes_to_two_states_it_flips_between_it_never_settles eightStep false
      ![true, false, false, true, true, false, false, false] ![false, false, false, false, false, false, false, false]
      ![true, true, true, true, true, true, true, true] 2 (by funext j; fin_cases j <;> rfl)
      (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
      (fun h => absurd (congrFun h 0) (by decide)),
   where_the_step_all_at_once_comes_to_two_states_it_flips_between_it_never_settles eightStep false
      ![false, false, false, false, false, false, true, false] ![false, false, false, false, false, false, false, false]
      ![true, true, true, true, true, true, true, true] 4 (by funext j; fin_cases j <;> rfl)
      (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
      (fun h => absurd (congrFun h 0) (by decide)),
   where_the_step_all_at_once_comes_to_two_states_it_flips_between_it_never_settles eightStep false
      ![false, false, false, false, false, true, true, false] ![false, false, false, false, false, false, false, false]
      ![true, true, true, true, true, true, true, true] 4 (by funext j; fin_cases j <;> rfl)
      (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
      (fun h => absurd (congrFun h 0) (by decide)),
   where_the_step_all_at_once_comes_to_two_states_it_flips_between_it_never_settles eightStep true
      ![false, false, false, false, false, false, false, false] ![false, false, false, false, false, false, false, false]
      ![false, true, true, true, false, true, true, true] 0 (by funext j; fin_cases j <;> rfl)
      (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
      (fun h => absurd (congrFun h 1) (by decide)),
   where_the_step_all_at_once_comes_to_two_states_it_flips_between_it_never_settles eightStep true
      ![false, false, false, false, false, false, false, true] ![false, false, false, false, false, false, false, false]
      ![false, true, true, true, false, true, true, true] 2 (by funext j; fin_cases j <;> rfl)
      (by funext j; fin_cases j <;> rfl) (by funext j; fin_cases j <;> rfl)
      (fun h => absurd (congrFun h 1) (by decide))⟩

/-- **3. By single turns, each state of the pair of 5 December reaches both settled states at unmarked input.** -/
theorem by_single_turns_each_state_of_the_pair_of_5_December_reaches_both_settled_states_at_unmarked_input :
    ReachedByTurns false ![true, false, false, false, true, false, false, false] ![false, false, true, false, true, false, false, true] ∧
      ReachedByTurns false ![true, false, false, false, true, false, false, false] ![true, false, false, true, false, false, true, false] ∧
      ReachedByTurns false ![true, false, false, true, true, false, false, false] ![false, false, true, false, true, false, false, true] ∧
      ReachedByTurns false ![true, false, false, true, true, false, false, false] ![true, false, false, true, false, false, true, false] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Relation.ReflTransGen (TurnsOne false) _ _
    have h1 : TurnsOne false ![true, false, false, false, true, false, false, false] ![true, false, false, false, true, false, false, true] :=
      ⟨7, by decide, by funext j; fin_cases j <;> rfl⟩
    have h2 : TurnsOne false ![true, false, false, false, true, false, false, true] ![false, false, false, false, true, false, false, true] :=
      ⟨0, by decide, by funext j; fin_cases j <;> rfl⟩
    have h3 : TurnsOne false ![false, false, false, false, true, false, false, true] ![false, false, true, false, true, false, false, true] :=
      ⟨2, by decide, by funext j; fin_cases j <;> rfl⟩
    exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2 (Relation.ReflTransGen.head h3 (Relation.ReflTransGen.refl)))
  · show Relation.ReflTransGen (TurnsOne false) _ _
    have h1 : TurnsOne false ![true, false, false, false, true, false, false, false] ![true, false, false, false, true, false, true, false] :=
      ⟨6, by decide, by funext j; fin_cases j <;> rfl⟩
    have h2 : TurnsOne false ![true, false, false, false, true, false, true, false] ![true, false, false, false, false, false, true, false] :=
      ⟨4, by decide, by funext j; fin_cases j <;> rfl⟩
    have h3 : TurnsOne false ![true, false, false, false, false, false, true, false] ![true, false, false, true, false, false, true, false] :=
      ⟨3, by decide, by funext j; fin_cases j <;> rfl⟩
    exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2 (Relation.ReflTransGen.head h3 (Relation.ReflTransGen.refl)))
  · show Relation.ReflTransGen (TurnsOne false) _ _
    have h1 : TurnsOne false ![true, false, false, true, true, false, false, false] ![true, false, false, false, true, false, false, false] :=
      ⟨3, by decide, by funext j; fin_cases j <;> rfl⟩
    have h2 : TurnsOne false ![true, false, false, false, true, false, false, false] ![true, false, false, false, true, false, false, true] :=
      ⟨7, by decide, by funext j; fin_cases j <;> rfl⟩
    have h3 : TurnsOne false ![true, false, false, false, true, false, false, true] ![false, false, false, false, true, false, false, true] :=
      ⟨0, by decide, by funext j; fin_cases j <;> rfl⟩
    have h4 : TurnsOne false ![false, false, false, false, true, false, false, true] ![false, false, true, false, true, false, false, true] :=
      ⟨2, by decide, by funext j; fin_cases j <;> rfl⟩
    exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2 (Relation.ReflTransGen.head h3 (Relation.ReflTransGen.head h4 (Relation.ReflTransGen.refl))))
  · show Relation.ReflTransGen (TurnsOne false) _ _
    have h1 : TurnsOne false ![true, false, false, true, true, false, false, false] ![true, false, false, true, true, false, true, false] :=
      ⟨6, by decide, by funext j; fin_cases j <;> rfl⟩
    have h2 : TurnsOne false ![true, false, false, true, true, false, true, false] ![true, false, false, true, false, false, true, false] :=
      ⟨4, by decide, by funext j; fin_cases j <;> rfl⟩
    exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2 (Relation.ReflTransGen.refl))

/-- **4. By single turns, each state of the pair of 28 November for one step reaches both settled states at unmarked input.** -/
theorem by_single_turns_each_state_of_the_pair_of_28_November_for_one_step_reaches_both_settled_states :
    ReachedByTurns false ![false, false, false, false, false, false, true, false] ![false, false, true, false, true, false, false, true] ∧
      ReachedByTurns false ![false, false, false, false, false, false, true, false] ![true, false, false, true, false, false, true, false] ∧
      ReachedByTurns false ![false, false, false, false, false, true, true, false] ![false, false, true, false, true, false, false, true] ∧
      ReachedByTurns false ![false, false, false, false, false, true, true, false] ![true, false, false, true, false, false, true, false] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Relation.ReflTransGen (TurnsOne false) _ _
    have h1 : TurnsOne false ![false, false, false, false, false, false, true, false] ![false, true, false, false, false, false, true, false] :=
      ⟨1, by decide, by funext j; fin_cases j <;> rfl⟩
    have h2 : TurnsOne false ![false, true, false, false, false, false, true, false] ![false, true, true, false, false, false, true, false] :=
      ⟨2, by decide, by funext j; fin_cases j <;> rfl⟩
    have h3 : TurnsOne false ![false, true, true, false, false, false, true, false] ![false, true, true, false, false, false, false, false] :=
      ⟨6, by decide, by funext j; fin_cases j <;> rfl⟩
    have h4 : TurnsOne false ![false, true, true, false, false, false, false, false] ![false, false, true, false, false, false, false, false] :=
      ⟨1, by decide, by funext j; fin_cases j <;> rfl⟩
    have h5 : TurnsOne false ![false, false, true, false, false, false, false, false] ![false, false, true, false, true, false, false, false] :=
      ⟨4, by decide, by funext j; fin_cases j <;> rfl⟩
    have h6 : TurnsOne false ![false, false, true, false, true, false, false, false] ![false, false, true, false, true, false, false, true] :=
      ⟨7, by decide, by funext j; fin_cases j <;> rfl⟩
    exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2 (Relation.ReflTransGen.head h3 (Relation.ReflTransGen.head h4 (Relation.ReflTransGen.head h5 (Relation.ReflTransGen.head h6 (Relation.ReflTransGen.refl))))))
  · show Relation.ReflTransGen (TurnsOne false) _ _
    have h1 : TurnsOne false ![false, false, false, false, false, false, true, false] ![true, false, false, false, false, false, true, false] :=
      ⟨0, by decide, by funext j; fin_cases j <;> rfl⟩
    have h2 : TurnsOne false ![true, false, false, false, false, false, true, false] ![true, false, false, true, false, false, true, false] :=
      ⟨3, by decide, by funext j; fin_cases j <;> rfl⟩
    exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2 (Relation.ReflTransGen.refl))
  · show Relation.ReflTransGen (TurnsOne false) _ _
    have h1 : TurnsOne false ![false, false, false, false, false, true, true, false] ![false, true, false, false, false, true, true, false] :=
      ⟨1, by decide, by funext j; fin_cases j <;> rfl⟩
    have h2 : TurnsOne false ![false, true, false, false, false, true, true, false] ![false, true, true, false, false, true, true, false] :=
      ⟨2, by decide, by funext j; fin_cases j <;> rfl⟩
    have h3 : TurnsOne false ![false, true, true, false, false, true, true, false] ![false, true, true, false, false, true, false, false] :=
      ⟨6, by decide, by funext j; fin_cases j <;> rfl⟩
    have h4 : TurnsOne false ![false, true, true, false, false, true, false, false] ![false, false, true, false, false, true, false, false] :=
      ⟨1, by decide, by funext j; fin_cases j <;> rfl⟩
    have h5 : TurnsOne false ![false, false, true, false, false, true, false, false] ![false, false, true, false, true, true, false, false] :=
      ⟨4, by decide, by funext j; fin_cases j <;> rfl⟩
    have h6 : TurnsOne false ![false, false, true, false, true, true, false, false] ![false, false, true, false, true, false, false, false] :=
      ⟨5, by decide, by funext j; fin_cases j <;> rfl⟩
    have h7 : TurnsOne false ![false, false, true, false, true, false, false, false] ![false, false, true, false, true, false, false, true] :=
      ⟨7, by decide, by funext j; fin_cases j <;> rfl⟩
    exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2 (Relation.ReflTransGen.head h3 (Relation.ReflTransGen.head h4 (Relation.ReflTransGen.head h5 (Relation.ReflTransGen.head h6 (Relation.ReflTransGen.head h7 (Relation.ReflTransGen.refl)))))))
  · show Relation.ReflTransGen (TurnsOne false) _ _
    have h1 : TurnsOne false ![false, false, false, false, false, true, true, false] ![true, false, false, false, false, true, true, false] :=
      ⟨0, by decide, by funext j; fin_cases j <;> rfl⟩
    have h2 : TurnsOne false ![true, false, false, false, false, true, true, false] ![true, false, false, true, false, true, true, false] :=
      ⟨3, by decide, by funext j; fin_cases j <;> rfl⟩
    have h3 : TurnsOne false ![true, false, false, true, false, true, true, false] ![true, false, false, true, false, false, true, false] :=
      ⟨5, by decide, by funext j; fin_cases j <;> rfl⟩
    exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2 (Relation.ReflTransGen.head h3 (Relation.ReflTransGen.refl)))

/-- **5. By single turns, each state of the pair of 28 November for a knock, after its feed-back, reaches both settled states at marked input.** -/
theorem by_single_turns_each_state_of_the_pair_of_28_November_for_a_knock_reaches_both_settled_states :
    ReachedByTurns true ![false, false, false, false, false, false, false, false] ![false, false, true, false, false, true, true, false] ∧
      ReachedByTurns true ![false, false, false, false, false, false, false, false] ![false, true, false, true, false, false, false, true] ∧
      ReachedByTurns true ![false, false, false, false, false, false, false, true] ![false, false, true, false, false, true, true, false] ∧
      ReachedByTurns true ![false, false, false, false, false, false, false, true] ![false, true, false, true, false, false, false, true] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Relation.ReflTransGen (TurnsOne true) _ _
    have h1 : TurnsOne true ![false, false, false, false, false, false, false, false] ![false, false, true, false, false, false, false, false] :=
      ⟨2, by decide, by funext j; fin_cases j <;> rfl⟩
    have h2 : TurnsOne true ![false, false, true, false, false, false, false, false] ![false, false, true, false, false, true, false, false] :=
      ⟨5, by decide, by funext j; fin_cases j <;> rfl⟩
    have h3 : TurnsOne true ![false, false, true, false, false, true, false, false] ![false, false, true, false, false, true, true, false] :=
      ⟨6, by decide, by funext j; fin_cases j <;> rfl⟩
    exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2 (Relation.ReflTransGen.head h3 (Relation.ReflTransGen.refl)))
  · show Relation.ReflTransGen (TurnsOne true) _ _
    have h1 : TurnsOne true ![false, false, false, false, false, false, false, false] ![false, true, false, false, false, false, false, false] :=
      ⟨1, by decide, by funext j; fin_cases j <;> rfl⟩
    have h2 : TurnsOne true ![false, true, false, false, false, false, false, false] ![false, true, false, true, false, false, false, false] :=
      ⟨3, by decide, by funext j; fin_cases j <;> rfl⟩
    have h3 : TurnsOne true ![false, true, false, true, false, false, false, false] ![false, true, false, true, false, false, false, true] :=
      ⟨7, by decide, by funext j; fin_cases j <;> rfl⟩
    exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2 (Relation.ReflTransGen.head h3 (Relation.ReflTransGen.refl)))
  · show Relation.ReflTransGen (TurnsOne true) _ _
    have h1 : TurnsOne true ![false, false, false, false, false, false, false, true] ![false, false, true, false, false, false, false, true] :=
      ⟨2, by decide, by funext j; fin_cases j <;> rfl⟩
    have h2 : TurnsOne true ![false, false, true, false, false, false, false, true] ![false, false, true, false, false, true, false, true] :=
      ⟨5, by decide, by funext j; fin_cases j <;> rfl⟩
    have h3 : TurnsOne true ![false, false, true, false, false, true, false, true] ![false, false, true, false, false, true, false, false] :=
      ⟨7, by decide, by funext j; fin_cases j <;> rfl⟩
    have h4 : TurnsOne true ![false, false, true, false, false, true, false, false] ![false, false, true, false, false, true, true, false] :=
      ⟨6, by decide, by funext j; fin_cases j <;> rfl⟩
    exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2 (Relation.ReflTransGen.head h3 (Relation.ReflTransGen.head h4 (Relation.ReflTransGen.refl))))
  · show Relation.ReflTransGen (TurnsOne true) _ _
    have h1 : TurnsOne true ![false, false, false, false, false, false, false, true] ![false, true, false, false, false, false, false, true] :=
      ⟨1, by decide, by funext j; fin_cases j <;> rfl⟩
    have h2 : TurnsOne true ![false, true, false, false, false, false, false, true] ![false, true, false, true, false, false, false, true] :=
      ⟨3, by decide, by funext j; fin_cases j <;> rfl⟩
    exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2 (Relation.ReflTransGen.refl))

/-- **6. So from a state that is not settled the end is not fixed by the state.** -/
theorem so_from_a_state_that_is_not_settled_the_end_is_not_fixed_by_the_state :
    ∃ (a : Bool) (s e e' : Fin 8 → Bool), eightStep a s ≠ s ∧ e ≠ e' ∧ eightStep a e = e ∧
      eightStep a e' = e' ∧ ReachedByTurns a s e ∧ ReachedByTurns a s e' := by
  obtain ⟨h1, h2, _, _⟩ :=
    by_single_turns_each_state_of_the_pair_of_5_December_reaches_both_settled_states_at_unmarked_input
  exact ⟨false, _, _, _, fun h => absurd (congrFun h 7) (by decide),
    fun h => absurd (congrFun h 0) (by decide), by funext j; fin_cases j <;> rfl,
    by funext j; fin_cases j <;> rfl, h1, h2⟩

/-- **7. A single turn is a move in any order, and so is the step all at once wherever anything is
unsettled.** So both the archive's step and single turns are among the orders this morning's file ranges
over. -/
theorem a_single_turn_is_a_move_in_any_order_and_so_is_the_step_all_at_once :
    (∀ (a : Bool) (s s' : Fin 8 → Bool), TurnsOne a s s' → TurnsSome a s s') ∧
      ∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s ≠ s → TurnsSome a s (eightStep a s) := by
  constructor
  · rintro a s s' ⟨i, hi, rfl⟩
    refine ⟨fun h => hi ?_, fun j => ?_⟩
    · have hh := congrFun h i
      rw [Function.update_self] at hh
      exact hh
    · by_cases hj : j = i
      · right
        rw [hj, Function.update_self]
      · left
        rw [Function.update_of_ne hj]
  · intro a s h
    exact ⟨h, fun _ => Or.inr rfl⟩

/-- **8. The pair of 5 December is one single turn apart, at the first output.** So whatever single turns
reach from the state without that marker they reach from the state with it. -/
theorem the_pair_of_5_December_is_one_single_turn_apart_at_the_first_output :
    TurnsOne false ![true, false, false, true, true, false, false, false]
        ![true, false, false, false, true, false, false, false] ∧
      ∀ e, ReachedByTurns false ![true, false, false, false, true, false, false, false] e →
        ReachedByTurns false ![true, false, false, true, true, false, false, false] e := by
  have h : TurnsOne false ![true, false, false, true, true, false, false, false]
      ![true, false, false, false, true, false, false, false] :=
    ⟨3, by decide, by funext j; fin_cases j <;> rfl⟩
  exact ⟨h, fun _ he => Relation.ReflTransGen.head h he⟩

end APFSib.UnsettledStates
