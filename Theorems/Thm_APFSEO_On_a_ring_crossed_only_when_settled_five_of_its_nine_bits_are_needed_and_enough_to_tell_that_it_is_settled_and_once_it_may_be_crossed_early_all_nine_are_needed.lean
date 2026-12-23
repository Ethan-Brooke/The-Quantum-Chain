/-
name: APFSEO_On_a_ring_crossed_only_when_settled_five_of_its_nine_bits_are_needed_and_enough_to_tell_that_it_is_settled_and_once_it_may_be_crossed_early_all_nine_are_needed
title: On a ring crossed only when settled five of its nine bits are needed and enough to tell that it is settled, and once it may be crossed early all nine are needed
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Does a crossing have to wait for the previous one to finish?" (Closet apf-seo/mobius-completion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. five_correct, exactly_five: the input and gates 1, 5, 6 and 7.
 2. all_nine, early_false_positive: with early crossings the five can say settled when it is not.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheNineBitsOfARingAndWhichOfThemTellThatItIsSettled
import Theorems.Thm_APFSEO_If_at_most_one_gate_is_unstable_crossing_the_input_opens_one_single_response_exactly_when_the_ring_is_settled_and_a_ring_that_crosses_only_then_takes_a_knock_in_five_steps
import Definitions.Def_APFSEO_OneUnstableGateAndARuleThatCrossesTheInputOnlyWhenOneResponseOpens

set_option autoImplicit false

namespace CompletionStudy

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

theorem five_correct (z : St) (h : normalPath z) : ready z = true ↔ held z := by
  rcases h with a|⟨x,a,k,rfl⟩
  · rcases four z a with rfl|rfl|rfl|rfl <;> decide
  · rcases four x a with rfl|rfl|rfl|rfl <;> fin_cases k <;> decide +kernel

theorem exactly_five (s : Finset (Fin 9)) :
    sufficient normalPath s ↔ need ⊆ s := by
  constructor
  · intro suff
    have take (x y : St) (i : Fin 9) (a : held x) (b : held y) (k : Fin 4)
        (e : ∀ j : Fin 9, j ≠ i → bit x j = bit (pulse k.val y) j) : i ∈ s := by
      by_contra absent
      have p := suff x (pulse k.val y) (Or.inl a) (Or.inr ⟨y,b,k,rfl⟩)
        (fun j hj => e j (fun eq => absent (eq ▸ hj)))
      exact before_rest y b k.val k.isLt (p.mp a)
    intro i hi
    fin_cases i <;> first | exact absurd hi (by decide) | skip
    · exact take z0 z0 0 (by decide) (by decide) 0 (by decide)
    · exact take z3 z2 2 (by decide) (by decide) 3 (by decide)
    · exact take z1 z0 6 (by decide) (by decide) 3 (by decide)
    · exact take z0 z3 7 (by decide) (by decide) 3 (by decide)
    · exact take z2 z1 8 (by decide) (by decide) 3 (by decide)
  · intro sub x y a b e
    have g (i : Fin 9) (m : i ∈ need) := e i (sub m)
    have v : ready x = ready y := by
      change detector (bit x 0) (bit x 2) (bit x 6) (bit x 7) (bit x 8) =
        detector (bit y 0) (bit y 2) (bit y 6) (bit y 7) (bit y 8)
      rw [g 0 (by decide),g 2 (by decide),g 6 (by decide),g 7 (by decide),g 8 (by decide)]
    rw [← five_correct x a,← five_correct y b,v]

/-- Removing the one-crossing discipline makes every bit necessary.
    Each counterexample needs at most four actions from a settled state. -/
theorem all_nine (s : Finset (Fin 9)) : sufficient reachable s ↔ s = Finset.univ := by
  constructor
  · intro suff
    have take (x y : St) (i : Fin 9) (a : held x) (b : held y) (l : List Bool)
        (d : ¬ held (trace y l)) (e : ∀ j : Fin 9, j ≠ i → bit x j = bit (trace y l) j) : i ∈ s := by
      by_contra absent
      have p := suff x (trace y l) ⟨x,a,[],rfl⟩ ⟨y,b,l,rfl⟩
        (fun j hj => e j (fun eq => absent (eq ▸ hj)))
      exact d (p.mp a)
    apply Finset.eq_univ_of_forall
    intro i
    fin_cases i
    · exact take z0 z0 0 (by decide) (by decide) [true] (by decide) (by decide)
    · exact take z0 z0 1 (by decide) (by decide) [true,false,true] (by decide) (by decide)
    · exact take z1 z1 2 (by decide) (by decide) [true,false,true,false] (by decide) (by decide)
    · exact take z0 z0 3 (by decide) (by decide) [true,false,true,false] (by decide) (by decide)
    · exact take z2 z2 4 (by decide) (by decide) [true,false,true,false] (by decide) (by decide)
    · exact take z2 z2 5 (by decide) (by decide) [true,false,true] (by decide) (by decide)
    · exact take z1 z0 6 (by decide) (by decide) [true,false,false,false] (by decide) (by decide)
    · exact take z0 z3 7 (by decide) (by decide) [true,false,false,false] (by decide) (by decide)
    · exact take z2 z1 8 (by decide) (by decide) [true,false,false,false] (by decide) (by decide)
  · rintro rfl x y _ _ h
    have e : x = y := by
      refine Prod.ext (h 0 (Finset.mem_univ _)) ?_
      exact funext fun i => h i.succ (Finset.mem_univ _)
    rw [e]

theorem early_false_positive :
    let z := trace z0 [true,false,true]
    ready z = true ∧ ¬ held z ∧ (z.2 3,z.2 7) = (z0.2 3,z0.2 7) := by decide

end CompletionStudy
