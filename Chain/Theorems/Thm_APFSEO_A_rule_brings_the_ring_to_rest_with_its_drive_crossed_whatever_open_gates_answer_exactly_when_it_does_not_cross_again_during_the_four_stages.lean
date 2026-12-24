/-
name: APFSEO_A_rule_brings_the_ring_to_rest_with_its_drive_crossed_whatever_open_gates_answer_exactly_when_it_does_not_cross_again_during_the_four_stages
title: A rule brings the ring to rest with its drive crossed, whatever open gates answer, exactly when it does not cross again during the four stages
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When a common rotation survives gate perturbations" (Closet apf-seo/time-gate-perturbations-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. next_response, must_release, exact_test: exactly then.
 2. one_or_many: the same whether one gate answers at a time or many.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSEO_From_every_settled_start_and_at_each_of_the_four_stages_of_a_turn_there_is_a_net_of_answers_that_defeats_a_second_crossing
import Definitions.Def_APFSEO_TheSixteenNetsOfAnswers

set_option autoImplicit false

namespace FreeGate

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion CompletionStudy

theorem next_response {Uo : Options} (h : admits Uo) (safe : honest Uo)
    {a : St} (ha : held a) (k : ℕ) (hk : k < 4) :
    (∃ y, Uo (pulse k a) y) ∧
    ∀ y, Uo (pulse k a) y → ((pulse k a).1,y) = pulse (k+1) a := by
  obtain ⟨i,u⟩ := one_enabled a ha k hk
  refine ⟨⟨one (pulse k a) i,h _ _ ((u i).mpr rfl)⟩,?_⟩
  intro y e
  have q := safe _ _ e
  exact Prod.ext rfl (forced_update u q.1 q.2)

theorem must_release {Uo : Options} (ad : admits Uo) {a : St} (ha : held a)
    (k : ℕ) (hk : k < 4) (f : GateRule) (e : Back Uo f a.1 (pulse k a)) :
    f (pulse k a) = false := by
  obtain ⟨t⟩ := all_cuts a ha k hk
  exact no_cross ad t e

/-- Only the drive is specified at the first rest. A robust rule cannot
    reverse it again, even when only one gate at a time is released. -/
theorem exact_test {Uo : Options} (ad : admits Uo) (safe : honest Uo)
    (a : St) (ha : held a) (f : GateRule) :
    Back Uo f a.1 (flip a) ↔ ∀ k : ℕ, k < 4 → f (pulse k a) = false := by
  constructor
  · intro start
    have reaches : ∀ k : ℕ, k ≤ 4 → Back Uo f a.1 (pulse k a) := by
      intro k h
      induction k with
      | zero => exact start
      | succ k ih =>
        have b := ih (by omega)
        have w := must_release ad ha k h f b
        have un : ¬held (pulse k a) := before_rest a ha k h
        obtain ⟨⟨y,p⟩,q⟩ := next_response ad safe ha k h
        have advance {z : St} (l : Back Uo f a.1 z) (v : f z = false)
            (n : ¬held z) (r : Uo z y) : Back Uo f a.1 (z.1,y) := by
          cases l with
          | done e _ => contradiction
          | cross _ e _ => rw [v] at e;contradiction
          | release _ _ _ all => exact all y r
        rw [← q y p]
        exact advance b w un p
    exact fun k h => must_release ad ha k h f (reaches k (by omega))
  · intro policy
    have stop : Back Uo f a.1 (pulse 4 a) := by
      refine .done ((in_flight a ha 4 le_rfl).2.mpr rfl) ?_
      change (!a.1) ≠ a.1
      cases a.1 <;> decide
    have earlier (k : ℕ) (hk : k < 4) (t : Back Uo f a.1 (pulse (k+1) a)) :
        Back Uo f a.1 (pulse k a) := by
      obtain ⟨v,u⟩ := next_response ad safe ha k hk
      refine .release (before_rest a ha k hk) (policy k hk) v ?_
      intro y e
      rw [u y e]
      exact t
    exact earlier 0 (by decide) (earlier 1 (by decide)
      (earlier 2 (by decide) (earlier 3 (by decide) stop)))

theorem one_or_many (a : St) (ha : held a) (f : GateRule) :
    Back oneOnly f a.1 (flip a) ↔ Back change f a.1 (flip a) :=
  (exact_test scope.1.1 scope.1.2 a ha f).trans (exact_test scope.2.1 scope.2.2 a ha f).symm

end FreeGate
