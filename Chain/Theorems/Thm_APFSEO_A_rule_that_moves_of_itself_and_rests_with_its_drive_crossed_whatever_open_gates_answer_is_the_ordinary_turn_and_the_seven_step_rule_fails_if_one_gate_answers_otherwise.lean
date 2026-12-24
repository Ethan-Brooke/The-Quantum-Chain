/-
name: APFSEO_A_rule_that_moves_of_itself_and_rests_with_its_drive_crossed_whatever_open_gates_answer_is_the_ordinary_turn_and_the_seven_step_rule_fails_if_one_gate_answers_otherwise
title: A rule that moves of itself and rests with its drive crossed whatever open gates answer is the ordinary turn, and the seven step rule fails if one gate answers otherwise
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When a common rotation survives gate perturbations" (Closet apf-seo/time-gate-perturbations-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. compulsory, criterion, common: exactly the ordinary turn, for one ring and for two equal rings.
 2. undo_first, separating: how the other fails.
note: That a ring's own motion must stand up to this is a premise. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ARuleReadAsAChoiceOfWhenToCrossAndWhetherItStandsUpToEveryAnswer
import Theorems.Thm_APFSEO_A_rule_brings_the_ring_to_rest_with_its_drive_crossed_whatever_open_gates_answer_exactly_when_it_does_not_cross_again_during_the_four_stages
import Theorems.Thm_APFSEO_With_the_guarded_contact_tried_after_every_step_two_equal_rings_go_on_by_either_rule_with_no_crossing_from_it_one_pair_back_in_twenty_steps_and_the_other_in_twenty_eight
import Definitions.Def_APFSEO_ARuleForBothRingsWithTheContactTriedAfterEachStep

set_option autoImplicit false

namespace FreeGate

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion CompletionStudy

open RawOrbit (allowed fixed_tail begins standard clean exact_motion detour)

theorem compulsory {Uo : Options} (ad : admits Uo) (safe : honest Uo)
    {f : St → St} (move : ∀ z, allowed z (f z))
    (real : eventually f) (test : robust Uo f) : clean f := by
  intro a ha
  obtain ⟨n,r,d⟩ := real a ha
  have noFlip := (exact_test ad safe a ha (input f)).mp (test a ha)
  have trace (k : ℕ) (h : k ≤ 4) : k+1 ≤ n ∧ f^[k+1] a = pulse k a := by
    induction k with
    | zero =>
      have nz : n ≠ 0 := by rintro rfl; exact d rfl
      exact ⟨by omega,begins move ha d⟩
    | succ k ih =>
      obtain ⟨le,e⟩ := ih (by omega)
      have un : ¬ held (f^[k+1] a) := by rw [e]; exact before_rest a ha k h
      have lt : k+1 < n := lt_of_le_of_ne le (by intro t; rw [t] at un; contradiction)
      have moving : f (f^[k+1] a) ≠ f^[k+1] a := by
        intro fixed
        rw [fixed_tail f a le fixed] at r
        contradiction
      rw [Function.iterate_succ_apply' f (k+1),e]
      rw [e] at moving
      refine ⟨lt,?_⟩
      rcases move (pulse k a) with back|⟨same,update⟩
      · have w := noFlip k h
        unfold input at w
        rw [back] at w
        have p : ∀ z, decide ((CompletionStudy.flip z).1 ≠ z.1) ≠ false := by
          intro z
          change decide ((!z.1) ≠ z.1) ≠ false
          cases z.1 <;> decide
        exact (p _ w).elim
      · obtain ⟨i,singleGate⟩ := one_enabled a ha k h
        exact Prod.ext same (forced_update singleGate update (fun eq => moving (Prod.ext same eq)))
  have differing (i : ℕ) (l : 0 < i) (h : i ≤ 5) : (f^[i] a).1 ≠ a.1 := by
    cases i with
    | zero => omega
    | succ i =>
      rw [(trace i (by omega)).2]
      change (!a.1) ≠ a.1
      cases a.1 <;> decide
  refine ⟨5,?_,differing 5 (by decide) le_rfl,?_⟩
  · rw [(trace 4 le_rfl).2]
    exact (in_flight a ha 4 le_rfl).2.mpr rfl
  · intro i j l h e
    have nz : i ≠ 0 := by rintro rfl; exact e rfl
    exact differing j (by omega) h

theorem criterion {Uo : Options} (ad : admits Uo) (safe : honest Uo)
    {f : St → St} (move : ∀ z, allowed z (f z)) :
    (eventually f ∧ robust Uo f) ↔ standard f := by
  constructor
  · exact fun h => (exact_motion move).mp (compulsory ad safe move h.1 h.2)
  intro regular
  constructor
  · intro a ha
    obtain ⟨n,r,d,_⟩ := (exact_motion move).mpr regular a ha
    exact ⟨n,r,d⟩
  intro a ha
  apply (exact_test ad safe a ha _).mpr
  intro k h
  have first (i : ℕ) (e : i ≤ 4) : f^[i+1] a = pulse i a :=
    (regular a ha _).trans (steps a ha i e)
  have next := first (k+1) h
  rw [Function.iterate_succ_apply' f (k+1),first k (by omega)] at next
  unfold input
  rw [next]
  exact decide_eq_false (not_not.mpr rfl)

/-- A direct perturbation of the seven-move rule. Restoring the
    original drive enables the input gate to undo the first response. -/
theorem undo_first (a : St) (ha : held a) :
    detour^[3] a = flip (pulse 1 a) ∧
    ∃ i : Fin 8, hot (detour^[3] a) i ∧
      ((detour^[3] a).1,one (detour^[3] a) i) = a := by
  rw [RawOrbit.at_station a ha 3 (by decide)]
  refine ⟨rfl,?_⟩
  unfold hot
  rcases four a ha with rfl|rfl|rfl|rfl <;> decide +kernel

theorem separating :
    eventually detour ∧ ¬robust oneOnly detour ∧ ¬robust change detour := by
  have actual : eventually detour := by
    intro a ha
    refine ⟨7,?_,?_⟩
    · exact (RawOrbit.every_seventh a ha 7).mpr rfl
    · rw [(RawOrbit.perturbed_turn a ha).1]
      change (!a.1) ≠ a.1
      cases a.1 <;> decide
  have fails : ¬standard detour := by
    intro s
    exact (RawOrbit.interrupted z0 (by decide)).2 ((exact_motion RawOrbit.local_detour).mpr s z0 (by decide))
  exact ⟨actual,fun t => fails ((criterion scope.1.1 scope.1.2 RawOrbit.local_detour).mp ⟨actual,t⟩),
    fun t => fails ((criterion scope.2.1 scope.2.2 RawOrbit.local_detour).mp ⟨actual,t⟩)⟩

theorem common {F : Balance365.Policy} (symm : RawOrbit.exchange F)
    (localMove : ∀ z, allowed z (RawOrbit.onEqual F z))
    (real : eventually (RawOrbit.onEqual F)) (free : robust oneOnly (RawOrbit.onEqual F))
    (a : St) (ha : held a) (n : ℕ) :
    F^[n] (a,a) = (tick^[n] a,tick^[n] a) ∧
    F^[5*n] (a,a) = (knock^[n] a,knock^[n] a) :=
  RawOrbit.autonomous symm localMove (compulsory scope.1.1 scope.1.2 localMove real free) a ha n

end FreeGate
