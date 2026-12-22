/-
name: APFAuditor_one_unit_in_all_three_places_turned_at_once_changes_the_two_groupings_alike_exactly_when_the_two_places_turn_alike
title: One unit in all three places, turned at once, changes the two groupings alike exactly when the two places turn alike
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (251, 253, 255, 256 and 257), Closet branches auditor/251 to auditor/257, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. For a rule that adds and turns with either: on one unit where both groupings are live, they change alike under the
    common turn exactly when the two places turn alike.
 2. With the sense of that change as well, the rule is a fixed number times the product.
 3. Controls: the mirrored rule changes them oppositely; both mirrored agree with each other, and turn the other way.
note: As strong as its end, and not a second proof of it (MSG 594). No physical triple is shown. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_TheTwoGroupingsOfOneUnitTakenThreeTimes
import Theorems.Thm_APFSib_one_liar_is_the_quarter_turn_and_one_rule_for_what_two_hold_put_to_three_is_the_same_way_round
import Definitions.Def_APFSib_WhatOneOccupantsTurnSaysOfAnothersARuleForTwoAndTheSameRulePutToThree

set_option autoImplicit false

namespace Auditor251

open APFSib.Liar

variable (B : GaussianInt →+ GaussianInt →+ GaussianInt)

private theorem apart {x y : GaussianInt} (nz : x*y ≠ 0) :
    -(i*x)*y ≠ i*y*x := by
  intro h
  have h2 : (2 : GaussianInt) * (i * (x*y)) = 0 := by linear_combination -h
  have hi : i ≠ 0 := fun h => by have := congrArg Zsqrtd.im h; simp [i] at this
  exact (mul_ne_zero (by decide : (2 : GaussianInt) ≠ 0) (mul_ne_zero hi nz)) h2

/-- Only z,z,z and iz,iz,iz are compared. There is no test of
which position turned, no arbitrary-input associativity, and no sign r. -/
theorem sameUnit (t : TurnsTheJoint B) (z : GaussianInt)
    (nz : L B z * R B z ≠ 0) (same : Agrees B z) :
    Alike (fun a b => B a b) := by
  rcases t with ⟨f|f,g|g⟩
  · exact fun a b => (f a b).trans (g a b).symm
  · have e : B (i*z) (i*z) = B z z := by
      rw [f,g,mul_neg,← mul_assoc,i_sq,neg_one_mul,neg_neg]
    unfold Agrees L R at same
    rw [e,g,f] at same
    exact (apart nz same).elim
  · have e : B (i*z) (i*z) = B z z := by
      rw [f,g,← mul_assoc,i_sq,neg_one_mul,neg_neg]
    unfold Agrees L R at same
    rw [e,g,f] at same
    exact (apart (x:=R B z) (y:=L B z) (by rwa [mul_comm]) same.symm).elim
  · exact fun a b => (f a b).trans (g a b).symm

/-- Alike gives exactly the same common response for every diagonal. -/
theorem diagonalIff (t : TurnsTheJoint B) (z : GaussianInt)
    (nz : L B z * R B z ≠ 0) :
    Agrees B z ↔ Alike (fun a b => B a b) := by
  refine ⟨sameUnit B t z nz, fun h => ?_⟩
  have e : B (i*z) (i*z) = -B z z := by
    have c : B (i*z) (i*z) = B z (i*(i*z)) := h z (i*z)
    rw [c,← mul_assoc,i_sq,neg_one_mul,map_neg]
  unfold Agrees L R
  rcases t.1 with f|f
  · have g : ∀ a b, B a (i*b) = i * B a b := fun a b => (h a b).symm.trans (f a b)
    rw [e,g,f,map_neg,AddMonoidHom.neg_apply,map_neg]; ring
  · have g : ∀ a b, B a (i*b) = -(i * B a b) := fun a b => (h a b).symm.trans (f a b)
    rw [e,g,f,map_neg,AddMonoidHom.neg_apply,map_neg]; ring

/-- Agreement cannot tell both-forward from both-mirrored.
The measured sense of the same diagonal response can. -/
theorem fixesProduct (t : TurnsTheJoint B) (z : GaussianInt)
    (nz : L B z * R B z ≠ 0) (same : Agrees B z)
    (sense : L B (i*z) ≠ i * L B z) :
    ∀ a b, B a b = B 1 1 * (a*b) := by
  have h := sameUnit B t z nz same
  rcases t.1 with f|f
  · have g : ∀ a b, B a (i*b) = i * B a b := fun a b => (h a b).symm.trans (f a b)
    intro a b
    rw [show B a b = a * B 1 b from forward_is_multiple (B.flip b) (fun u => f u b) a,
        forward_is_multiple (B 1) (g 1) b]; ring
  · have g : ∀ a b, B a (i*b) = -(i * B a b) := fun a b => (h a b).symm.trans (f a b)
    have e : B (i*z) (i*z) = -B z z := by
      rw [f,g,mul_neg,neg_neg,← mul_assoc,i_sq,neg_one_mul]
    exfalso
    apply sense
    unfold L
    rw [e,g,map_neg,AddMonoidHom.neg_apply,mul_neg,neg_neg]

/-- All three inputs have the same value in each run.
The two readings still report opposite changes for the reflected map. -/
theorem mixed : L forthBack 1 = 1 ∧ R forthBack 1 = 1 ∧
    L forthBack i = -i ∧ R forthBack i = i := by decide +kernel

theorem bothMirrored : Agrees bothBack 1 ∧ L bothBack (i*1) = i * L bothBack 1 := by
  unfold Agrees
  decide +kernel

theorem bothForward : Agrees times 1 ∧ L times (i*1) = -(i * L times 1) := by
  unfold Agrees
  decide +kernel

end Auditor251
