/-
name: APFAuditor_if_each_place_with_some_fixed_partner_comes_back_at_four_and_not_at_two_the_rule_is_the_product_and_any_grouping_is_one
title: If each place, with some fixed partner, comes back at four and not at two, the rule is the product, and any grouping is one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (251, 253, 255, 256 and 257), Closet branches auditor/251 to auditor/257, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. A place turned backward comes back at two if at all.
 2. So if x to B(x,w) comes back at four and not at two for some w, and y to B(z,y) does for some z, then B is a fixed number
    times the product, any grouping of three is the same, and no first to join holds.
 3. A reading that follows the settled ring for its four knocks supplies such a run.
 4. Control: one place alone allows the mirror.
note: What ties the ring's four knocks to the pairing, in each place, is a condition and is not supplied. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_ARunThatComesBackAtFourAndNotAtTwoAndAReadingThatFollowsTheRing
import Theorems.Thm_APFSib_which_joined_first_is_no_fact_says_as_much_as_the_product_and_under_the_opposite_rule_the_first_shows
import Definitions.Def_APFSib_ThreeAtOnePlaceTheLastTwoJoinedFirstAndWhatTwoHoldAsHeldRings

set_option autoImplicit false

namespace Auditor255

open APFSib.Liar APFSib.Joining APFCalculus LawsOfForm

/-- An antilinear update squares to multiplication by a nonnegative norm.
    A four-step return is therefore already a two-step return. -/
theorem noMirror (c : G) : ¬ Four (fun x => star x * c) := by
  have never : star c * c + 1 ≠ 0 := by
    intro e
    have h := congrArg Zsqrtd.re e
    simp at h
    nlinarith [sq_nonneg c.re, sq_nonneg c.im]
  rintro ⟨x, e, d⟩
  simp only [star_mul', star_star] at e d
  apply d
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (x * star c * c - x) * (star c * c + 1) = 0 by
    linear_combination e)).resolve_right never

/-- Each side may use a different fixed partner and a different starting state.
    No comparison between the two runs and no orientation of either is given. -/
theorem feedback (B : PairLaw) (t : TurnsTheJoint B)
    (left : ∃ w, Four fun z => B z w)
    (right : ∃ z, Four fun w => B z w) :
    ∀ z w, B z w = B 1 1 * (z*w) := by
  obtain ⟨w, hw⟩ := left
  obtain ⟨z, hz⟩ := right
  have f : ∀ a b, B (i*a) b = i * B a b := by
    rcases t.1 with f|f
    · exact f
    · have k : (fun a => B a w) = fun a => star a * B 1 w :=
        funext (backward_is_mirrored_multiple (B.flip w) (fun a => f a w))
      rw [k] at hw
      exact (noMirror _ hw).elim
  have g : ∀ a b, B a (i*b) = i * B a b := by
    rcases t.2 with g|g
    · exact g
    · have k : (fun b => B z b) = fun b => star b * B z 1 :=
        funext (backward_is_mirrored_multiple (B z) (g z))
      rw [k] at hz
      exact (noMirror _ hz).elim
  intro a b
  rw [show B a b = a * B 1 b from forward_is_multiple (B.flip b) (fun u => f u b) a,
      forward_is_multiple (B 1) (g 1) b]
  ring

theorem fromRing (f : G → G) (h : OnRing f) : Four f := by
  obtain ⟨⟨a,s⟩,r,hs,d,h1,h2,h3,h4⟩ := h
  have ret := (settled_the_ring_turns_a_quarter_at_each_crossing a s hs).2.2
  refine ⟨r (a,s), ?_, ?_⟩
  · rw [← h1, ← h2, ← h3, ← h4, ret]
  · rw [← h1, ← h2]; exact d

/-- Neither a triple nor a comparison between two groupings is an input here.
    The precise outstanding bindings are the two OnRing hypotheses. -/
theorem regroup (B : PairLaw) (t : TurnsTheJoint B)
    (left : ∃ w, OnRing fun z => B z w)
    (right : ∃ z, OnRing fun w => B z w) :
    (∀ z w, B z w = B 1 1 * (z*w)) ∧
    (∀ z w u, B (B z w) u = B z (B w u)) ∧ NoFirstToJoin B := by
  obtain ⟨w,h⟩ := left
  obtain ⟨z,k⟩ := right
  have p := feedback B t ⟨w,fromRing _ h⟩ ⟨z,fromRing _ k⟩
  have e : ∀ a b c, three B a b c = threeR B a b c := by
    intro a b c
    unfold three threeR
    rw [p (B _ _) _,p _ (B _ _),p a b,p b c]; ring
  refine ⟨p,e,?_⟩
  have eq : three B = threeR B := funext fun a => funext fun b => funext (e a b)
  unfold NoFirstToJoin
  rw [eq]
  exact ⟨fun _ h => h,fun _ h => h⟩

/-- A fixed rule with identical intrinsic units, full four-cycles in both
    scanned outputs and even a genuine feedback cycle in one slot. -/
theorem scanFails :
    TurnsTheJoint forthBack ∧
    (∀ z w, forthBack (i*z) w = i * forthBack z w ∧
            forthBack z (i*w) = -(i * forthBack z w)) ∧
    Four (fun x => forthBack x i) ∧
    (∀ z, ¬ Four (fun y => forthBack z y)) ∧
    forthBack (forthBack i i) i = -i ∧ forthBack i (forthBack i i) = i ∧
    ¬ NoFirstToJoin forthBack := by
  have t := two_alone_may_be_opposite.2.1
  refine ⟨t,?_,⟨1,?_,?_⟩,?_,?_,?_,?_⟩
  · intro z w
    simp only [forthBack_apply,star_mul',star_i]; constructor <;> ring
  · decide
  · decide
  · intro z
    have h : (fun y => forthBack z y) = (fun y => star y * z) :=
      funext fun y => by rw [forthBack_apply,mul_comm]
    rw [h]; exact noMirror z
  · decide
  · decide
  · intro h
    have g := (no_first_to_join_decides forthBack ⟨1,1,two_alone_may_be_opposite.1⟩ t h).2 1 i
    exact (by decide : forthBack 1 i ≠ forthBack 1 1 * (1*i)) g

end Auditor255
