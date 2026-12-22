/-
name: APFAuditor_a_sum_of_three_pairs_of_actual_tallies_unchanged_with_the_two_changed_over_gives_the_same_way_round_and_the_two_groupings_equal
title: A sum of three pairs of actual tallies, unchanged with the two changed over, gives the same way round and the two groupings equal
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (251, 253, 255, 256 and 257), Closet branches auditor/251 to auditor/257, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. 1 + i and -1 + i are actual unit tallies one knock apart.
 2. If B(a,a) + B(b,b) + B(a,b) is B(a,a) + B(b,b) + B(b,a), up to ring names and a turn, the two are alike.
 3. Then the two groupings of any one number three times are equal on every ring.
 4. The hand is not given: both mirrored passes and is not the product.
note: The comparison is a hypothesis; no reason for it is given here. One letter differs from the research file: a map or a type named by a single capital there is V here, for the gate's rule. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_TwoUnitTalliesOneKnockApartAndTheSumOfThreePairsWithTheTwoChangedOver
import Theorems.Thm_APFSib_on_the_same_conditions_the_two_groupings_of_one_unit_change_alike_and_the_hand_is_left_open
import Theorems.Thm_APFBuilder_with_P6_one_unit_held_fixed_on_links_multiplies_again_and_again_any_grouping_is_one_run_and_what_is_missing_at_one_place_is_as_strong_as_the_product
import Definitions.Def_APFBuilder_OneHeldRingsTallyItsMirrorAndAPairingReadAcrossALink

set_option autoImplicit false

namespace Auditor256

open APFSib.Liar APFSib.Joining APFSib.TwoLiars Auditor251

open Builder.OneUnitAcross595

variable {n : ℕ}

theorem tallies :
    num (unit false false) = a ∧ num (unit true false) = b ∧ b = i*a ∧
    num (unit false false + unit false false + unit true false) = d ∧ d = p*a := by
  simp only [num_eq]
  decide

private theorem reverse {x y : Fin n → G} (s : SameHeld x y) : SameHeld y x := by
  obtain ⟨π,u,hu,h⟩ := s
  refine ⟨π.symm,u^3,by rw [← pow_mul,mul_comm,pow_mul,hu,one_pow],fun k => ?_⟩
  rw [h,Equiv.apply_symm_apply,← mul_assoc,← pow_succ,hu,one_mul]

private theorem collapse (x y c : Fin n → G) (s : SameHeld x y)
    (hx : ∀ k, x k = star p * (2*c k)) (hy : ∀ k, y k = p * (2*c k)) :
    ∀ k, c k = 0 := by
  obtain ⟨π,u,hu,h⟩ := s
  have e := mirror_is_not_undone (fun k => 2*c k) π u hu (fun k => by
    rw [← hy, ← hx, h])
  exact fun k => (mul_eq_zero.mp (e k)).resolve_left (by decide)

private theorem mixed (B : Law n) (s : SwapCheck B)
    (f : ∀ z w k, B z w k = z * star w * B 1 1 k) :
    ∀ k, B 1 1 k = 0 := by
  rcases s with h|h
  · apply collapse _ _ _ h
    · intro k; rw [f,show a * star d = star p * 2 by decide,mul_assoc]
    · intro k; rw [f,show d * star a = p * 2 by decide,mul_assoc]
  · apply collapse _ _ _ h
    · intro k
      simp only [leftSum,Pi.add_apply,f a a,f b b,f a b]
      rw [← add_mul,← add_mul,show a*star a+b*star b+a*star b = star p*2 by decide,mul_assoc]
    · intro k
      simp only [rightSum,Pi.add_apply,f a a,f b b,f b a]
      rw [← add_mul,← add_mul,show a*star a+b*star b+b*star a = p*2 by decide,mul_assoc]

/-- One comparison suffices, either an aggregate tally against one unit
    or a sum of three distinct ordered unit pairs against its transpose. -/
theorem exchange (B : Law n) (t : TurnsHeldRings B) (s : SwapCheck B) :
    ∀ z w, B z w = B w z := by
  rcases t with ⟨h|h,g|g⟩
  · have f : ∀ z w k, B z w k = z*w*B 1 1 k := by
      intro z w k
      rw [show B z w k = z * B 1 w k from forward_is_multiple ((ring B k).flip w) (fun x => h x w k) z,
          show B 1 w k = w * B 1 1 k from forward_is_multiple (ring B k 1) (fun x => g 1 x k) w]
      ring
    intro z w; funext k; rw [f z w,f w z,mul_comm z w]
  · have f : ∀ z w k, B z w k = z*star w*B 1 1 k := by
      intro z w k
      rw [show B z w k = z * B 1 w k from forward_is_multiple ((ring B k).flip w) (fun x => h x w k) z,
          show B 1 w k = star w * B 1 1 k from backward_is_mirrored_multiple (ring B k 1) (fun x => g 1 x k) w]
      ring
    have zero := mixed B s f
    intro z w; funext k; rw [f z w,f w z,zero,mul_zero,mul_zero]
  · have sf : SwapCheck B.flip := by
      rcases s with e|e
      · exact Or.inl (reverse e)
      · exact Or.inr (reverse e)
    have f : ∀ z w k, B.flip z w k = z*star w*B.flip 1 1 k := by
      intro z w k
      change B w z k = z*star w*B 1 1 k
      rw [show B w z k = star w * B 1 z k from backward_is_mirrored_multiple ((ring B k).flip z) (fun x => h x z k) w,
          show B 1 z k = z * B 1 1 k from forward_is_multiple (ring B k 1) (fun x => g 1 x k) z]
      ring
    have zero := mixed B.flip sf f
    intro z w; funext k
    change B.flip w z k = B.flip z w k
    rw [f z w,f w z,zero,mul_zero,mul_zero]
  · have f : ∀ z w k, B z w k = star z*star w*B 1 1 k := by
      intro z w k
      rw [show B z w k = star z * B 1 w k from backward_is_mirrored_multiple ((ring B k).flip w) (fun x => h x w k) z,
          show B 1 w k = star w * B 1 1 k from backward_is_mirrored_multiple (ring B k 1) (fun x => g 1 x k) w]
      ring
    intro z w; funext k; rw [f z w,f w z,mul_comm (star z) (star w)]

/-- Literal equality, including zero corners. The same component is reused. -/
theorem exactRepeated (B : Law n) (t : TurnsHeldRings B) (s : SwapCheck B) :
    (∀ z w, B (i*z) w = B z (i*w)) ∧
    (∀ k x, L (ring B k) x = R (ring B k) x) := by
  have c := exchange B t s
  refine ⟨the_same_either_way_makes_them_alike B t (fun z w =>
    ⟨Equiv.refl _,1,one_pow _,fun k => by rw [one_mul]; exact congrFun (c w z) k⟩),?_⟩
  intro k x
  exact congrFun (c (B x x k) x) k

/-- Only the two named assignments are used. -/
theorem encounter {V : Type*} [DecidableEq V] (H : Encounter V n)
    (e : Either H) (s : SameInEvery H) (m : NothingMore H)
    (A D : V) (B : Law n) (t : TurnsHeldRings B)
    (h : H A a D d (B a d)) (k : H A d D a (B d a)) :
    ∀ j x, L (ring B j) x = R (ring B j) x :=
  (exactRepeated B t (.inl (the_same_with_the_numbers_changed_over H e s m A D a d _ _ h k))).2

/-- Even symmetric pairing need not be associative on arbitrary triples. -/
theorem hand : bothBack (bothBack a a) b ≠ bothBack a (bothBack a b) := by decide

end Auditor256
