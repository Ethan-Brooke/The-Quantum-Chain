/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFPaper5_K1_pair_parity
title: Rearranging the distinctions of one record of a pair, under any naming of the sides, keeps whether the two are opposed on an even or an odd number of distinctions; turning one distinction over changes it; so does no step done twice
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's direction of 2026-11-13 18:39 HST ("Derive hold answer"). Def_APFPaper5_K1_PairParity.
 Thm_APFPaper5_K1_rearrangement. Thm_APFPaper5_K1_two_marks_minimum.
consumes_inputs: none.
statement: (pairSign_same) two equal records have sign one. (pairSign_mul_self) the sign is one or minus one.
 (pairSign_rearrange_one) rearranging the distinctions of one record of a pair keeps the sign.
 (pairSign_rename_one, turnSign_mul_self) reading distinctions of one record the other way multiplies the
 sign by minus one for each distinction read the other way. (pairSign_rearrange_any_naming) a rearrangement
 carried out under any naming of the sides keeps the sign. (pairSign_turn_one_over) turning one distinction of
 one record over changes the sign. (other_parity_not_reached_by_rearranging,
 one_opposition_not_reached_by_rearranging) so no rearrangement, under any naming, takes a record to one whose
 sign with a third record is the other one; in particular from two equal records it never reaches a pair
 opposed on exactly one distinction. (double_step_keeps_pairSign, turning_one_over_is_not_a_double_step) a hold
 step done twice keeps the sign, so turning one distinction over is not any hold step done twice.
reading: "permutation of the distinctions" and "turning one over" are not the same thing under a change of
 naming. Rearranging moves the relation between two records two oppositions at a time, in every naming.
not_claimed: that a hold is a rearrangement of the distinctions; that holds have halves (a candidate of pass
 10, not adopted); anything about which potential states are actual.
-/
import Definitions.Def_APFPaper5_K1_PairParity
import Theorems.Thm_APFPaper5_K1_two_marks_minimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace APFPaper5.K1

theorem side_xor (a b : Bool) : side (xor a b) = side (!a) * side b := by
  cases a <;> cases b <;> simp [side]

theorem side_mul_self (b : Bool) : side b * side b = 1 := by
  cases b <;> simp [side]

theorem pairSign_same {D : Type*} (S : Finset D) (v : D → Bool) : pairSign S v v = 1 := by
  unfold pairSign
  rw [Finset.prod_congr rfl (fun d _ => side_mul_self (v d)), Finset.prod_const_one]

theorem pairSign_mul_self {D : Type*} (S : Finset D) (v w : D → Bool) :
    pairSign S v w * pairSign S v w = 1 := by
  unfold pairSign
  rw [← Finset.prod_mul_distrib]
  have h : ∀ d : D, (side (v d) * side (w d)) * (side (v d) * side (w d)) = 1 := fun d => by
    have a := side_mul_self (v d)
    have b := side_mul_self (w d)
    calc (side (v d) * side (w d)) * (side (v d) * side (w d))
        = (side (v d) * side (v d)) * (side (w d) * side (w d)) := by ring
      _ = 1 := by rw [a, b, one_mul]
  rw [Finset.prod_congr rfl (fun d _ => h d), Finset.prod_const_one]

theorem turnSign_mul_self {D : Type*} (S : Finset D) (f : D → Bool) :
    (∏ d ∈ S, side (!(f d))) * (∏ d ∈ S, side (!(f d))) = 1 := by
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun d _ => side_mul_self (!(f d))),
    Finset.prod_const_one]

theorem pairSign_rearrange_one {D : Type*} [Fintype D] (sigma : D ≃ D) (v w : D → Bool) :
    pairSign Finset.univ v (rearrange sigma w) = pairSign Finset.univ v w := by
  unfold pairSign rearrange
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Equiv.prod_comp sigma (fun d => side (w d))]

theorem pairSign_rename_one {D : Type*} (S : Finset D) (f v w : D → Bool) :
    pairSign S v (rename f w) = (∏ d ∈ S, side (!(f d))) * pairSign S v w := by
  unfold pairSign rename
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun d _ => by rw [side_xor]; ring)

theorem pairSign_rearrange_any_naming {D : Type*} [Fintype D] (f : D → Bool) (sigma : D ≃ D)
    (v w : D → Bool) :
    pairSign Finset.univ v (rename f (rearrange sigma (rename f w))) = pairSign Finset.univ v w := by
  rw [pairSign_rename_one, pairSign_rearrange_one, pairSign_rename_one, ← mul_assoc,
    turnSign_mul_self, one_mul]

theorem pairSign_turn_one_over {D : Type*} [DecidableEq D] (S : Finset D) (d0 : D) (hd0 : d0 ∈ S)
    (v w : D → Bool) :
    pairSign S v (Function.update w d0 (!(w d0))) = - pairSign S v w := by
  unfold pairSign
  rw [← Finset.mul_prod_erase S (fun d => side (v d) * side (Function.update w d0 (!(w d0)) d)) hd0,
    ← Finset.mul_prod_erase S (fun d => side (v d) * side (w d)) hd0]
  have h : ∏ d ∈ S.erase d0, side (v d) * side (Function.update w d0 (!(w d0)) d)
      = ∏ d ∈ S.erase d0, side (v d) * side (w d) :=
    Finset.prod_congr rfl (fun d hd => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hd)])
  rw [h, Function.update_self, side_not]
  ring

theorem other_parity_not_reached_by_rearranging {D : Type*} [Fintype D] (v w w' : D → Bool)
    (h : pairSign Finset.univ v w' = - pairSign Finset.univ v w) (f : D → Bool) (sigma : D ≃ D) :
    rename f (rearrange sigma (rename f w)) ≠ w' := by
  intro e
  have h1 := pairSign_rearrange_any_naming f sigma v w
  rw [e, h] at h1
  have sq := pairSign_mul_self Finset.univ v w
  have hp : pairSign Finset.univ v w = 0 := by linarith
  rw [hp] at sq
  norm_num at sq

theorem one_opposition_not_reached_by_rearranging {D : Type*} [Fintype D] [DecidableEq D]
    (v : D → Bool) (d0 : D) (f : D → Bool) (sigma : D ≃ D) :
    rename f (rearrange sigma (rename f v)) ≠ Function.update v d0 (!(v d0)) :=
  other_parity_not_reached_by_rearranging v v _
    (pairSign_turn_one_over Finset.univ d0 (Finset.mem_univ d0) v v) f sigma

theorem double_step_keeps_pairSign {D : Type*} [Fintype D] (f : D → Bool) (sigma : D ≃ D)
    (v w : D → Bool) :
    pairSign Finset.univ v (holdStep f sigma (holdStep f sigma w)) = pairSign Finset.univ v w := by
  unfold holdStep
  rw [pairSign_rename_one, pairSign_rearrange_one, pairSign_rename_one, pairSign_rearrange_one,
    ← mul_assoc, turnSign_mul_self, one_mul]

theorem turning_one_over_is_not_a_double_step {D : Type*} [Fintype D] [DecidableEq D]
    (w : D → Bool) (d0 : D) (f : D → Bool) (sigma : D ≃ D) :
    holdStep f sigma (holdStep f sigma w) ≠ Function.update w d0 (!(w d0)) := by
  intro e
  have h1 := double_step_keeps_pairSign f sigma w w
  rw [e, pairSign_turn_one_over Finset.univ d0 (Finset.mem_univ d0), pairSign_same] at h1
  linarith

end APFPaper5.K1
