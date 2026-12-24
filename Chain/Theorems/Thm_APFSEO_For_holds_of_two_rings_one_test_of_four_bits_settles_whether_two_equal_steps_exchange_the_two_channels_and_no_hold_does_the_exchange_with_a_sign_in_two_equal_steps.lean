/-
name: APFSEO_For_holds_of_two_rings_one_test_of_four_bits_settles_whether_two_equal_steps_exchange_the_two_channels_and_no_hold_does_the_exchange_with_a_sign_in_two_equal_steps
title: For holds of two rings one test of four bits settles whether two equal steps exchange the two channels, and no hold does the exchange with a sign in two equal steps
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can two APF rings carry a coherent half-flip?" (Closet apf-seo/mobius-two-rings-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. opposite_after_two, one_test_iff, one_raw_test: if the step taken twice brings alike to opposed, it does the exchange everywhere.
 2. no_signed_half, signed_with_crossing: the signed exchange is had by a turn twice and a crossing, not by two equal steps.
 3. unequal_control: two unequal steps can do the plain exchange with no half and half at the middle.
note: An APF SEO side study. It asks for no change of count. The weights are squared sizes, and no chance is read from them. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSEO_No_hold_of_two_rings_outputs_can_be_cut_into_eight_equal_holds_unless_it_moves_nothing_so_no_family_of_such_holds_that_adds_up_in_time_moves_anything

set_option autoImplicit false

namespace TwoRingStudy

open APFSib.MobiusOccupant.ContextHoldReach APFOccupant.StripForm MobiusStudy Complex

private theorem index_twice (σ : Equiv.Perm (Fin 2)) (j : Fin 2) : σ (σ j) = j := by
  by_cases h : σ j = j
  · rw [h,h]
  have hh : σ (σ j) ≠ σ j := σ.injective.ne h
  omega

/-- Squaring a rearrangement removes its permutation of the two rings.
    Changing the relative input sign therefore changes the same output sign. -/
theorem opposite_after_two {F : Raw → Raw} (h : OutputForm F) :
    readPair (F (F opposite)) = reenter (readPair (F (F same))) := by
  obtain ⟨σ,u,act⟩ := output_structure h
  have sq (o : Raw) (j : Fin 2) :
      phases (F (F o)) j = u j * (u (σ j) * phases o j) := by
    rw [act,act,index_twice]
  have s0 : phases same 0 = 1 := rfl
  have s1 : phases same 1 = 1 := rfl
  have o0 : phases opposite 0 = 1 := rfl
  have o1 : phases opposite 1 = -1 := rfl
  apply Prod.ext <;> simp [readPair,decode,direct,reenter,sq,s0,s1,o0,o1]
  ring

theorem one_test_iff {F : Raw → Raw} (h : OutputForm F) :
    SwapsTwice F ↔ readPair (F (F same)) = ket1 := by
  refine ⟨And.left, fun e => ⟨e,?_⟩⟩
  rw [opposite_after_two h,e]
  rfl

/-- The premise on the repeated action is literally an equality of four bits. -/
theorem one_raw_test {F : Raw → Raw} (h : OutputForm F) (swap : F (F same) = opposite) :
    (∀ o, readPair (F (F o)) = reenter (readPair o)) ∧
    Balanced (readPair (F same)) ∧ Balanced (readPair (F opposite)) ∧
    Balanced (readPair (invert (F same))) ∧
    (∃ c : ℂ, normSq c = 1 ∧ readPair (F (invert (F same))) = c • ket0) := by
  have tests := (one_test_iff h).mpr (by rw [swap,endpoints.2])
  obtain ⟨Uo,act⟩ := linear_readout h
  obtain ⟨a,b,c,_,d⟩ := balanced_and_interfering h tests
  refine ⟨?_,a,b,c,d⟩
  intro o
  rw [← act, ← act, square_from_tests act tests, unsigned]

theorem second_raw_test : second (second same) = opposite := by
  funext ⟨i,b⟩
  fin_cases i <;> cases b <;> rfl

/-- No single common global factor repairs the signed return. -/
theorem no_signed_half {F : Raw → Raw} (h : OutputForm F) (c : ℂ) (hc : c ≠ 0) :
    ¬ ∀ o, readPair (F (F o)) = c • APFOccupant.StripForm.round (readPair o) := by
  intro hsq
  have e := opposite_after_two h
  rw [hsq,hsq,endpoints.1,endpoints.2] at e
  have e0 := congrArg Prod.fst e
  simp [ket0,ket1,APFOccupant.StripForm.round,crossOne,reenter] at e0
  exact hc (by linear_combination -e0 / 2)

/-- The signed return is possible by appending the crossing to the double knock. -/
theorem signed_with_crossing (o : Raw) :
    readPair (invert (second (second o))) = APFOccupant.StripForm.round (readPair o) := by
  rw [invert_is_crossing,second_twice]
  rfl

/-- Equality of the two steps matters, even for an identical final raw action. -/
theorem unequal_control :
    OutputForm id ∧ OutputForm (second ∘ second) ∧
    (∀ o : Raw, readPair ((second ∘ second) (id o)) = reenter (readPair o)) ∧
    ¬ Balanced (readPair (id same)) := by
  refine ⟨identity_control.1, ?_, second_twice, ?_⟩
  · have eq : second ∘ second = mono 1 (fun _ => false) (fun j => decide (j = 1)) := by
      funext o ⟨i,b⟩
      fin_cases i <;> cases b <;> simp [second,mono]
    rw [eq]
    exact mono_output _ _ _
  · simp [endpoints.1,Balanced,ket0]

end TwoRingStudy
