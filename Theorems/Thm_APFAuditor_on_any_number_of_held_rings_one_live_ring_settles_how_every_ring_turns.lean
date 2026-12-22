/-
name: APFAuditor_on_any_number_of_held_rings_one_live_ring_settles_how_every_ring_turns
title: On any number of held rings, one live ring settles how every ring turns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (251, 253, 255, 256 and 257), Closet branches auditor/251 to auditor/257, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. If a turn of either is one turn of every ring, and both groupings of one unit are live on one ring and turn by -i there,
    then on every ring which joined first is no fact.
note: The other rings may hold nothing. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFAuditor_no_first_to_join_holds_exactly_when_both_groupings_of_one_live_unit_turn_by_minus_i

set_option autoImplicit false

namespace Auditor253

open APFSib.Liar APFSib.Joining Auditor251

private theorem split {x : GaussianInt} (h : x ≠ 0) : i*x ≠ -(i*x) := by
  intro e
  have hi : i ≠ 0 := fun h => by have := congrArg Zsqrtd.im h; simp [i] at this
  have twice : (2 : GaussianInt) * (i*x) = 0 := by linear_combination e
  exact (mul_ne_zero (by decide : (2 : GaussianInt) ≠ 0) (mul_ne_zero hi h)) twice

/-- Uniformity across components is exactly Sib's TurnsHeldRings hypothesis.
    A single nonzero component then suffices. The other components may vanish. -/
theorem oneLiveRing {n : ℕ}
    (B : GaussianInt →+ GaussianInt →+ (Fin n → GaussianInt)) (t : TurnsHeldRings B)
    (k : Fin n) (nz : B 1 1 k ≠ 0)
    (live : L (ring B k) 1 * R (ring B k) 1 ≠ 0)
    (left : L (ring B k) (i*1) = -(i * L (ring B k) 1))
    (right : R (ring B k) (i*1) = -(i * R (ring B k) 1)) :
    ∀ j a b, B a b j = B 1 1 j * (a*b) := by
  have t₀ : TurnsTheJoint (ring B k) :=
    ⟨t.1.imp (fun h x y => h x y k) (fun h x y => h x y k),
     t.2.imp (fun h x y => h x y k) (fun h x y => h x y k)⟩
  have g : ∃ x y, ring B k x y ≠ 0 := ⟨1,1,nz⟩
  have h := (atOneUnit _ g t₀ 1 live).2 ⟨left,right⟩
  have fact : ∀ a b, B a b k = B 1 1 k * (a*b) := (no_first_to_join_decides _ g t₀ h).2
  have f : ∀ a b j, B (i*a) b j = i * B a b j := by
    rcases t.1 with f|f
    · exact f
    · exact (split nz (by calc
        i * B 1 1 k = B (i*1) 1 k := by rw [fact (i*1) 1]; ring
        _ = _ := f 1 1 k)).elim
  have d : ∀ a b j, B a (i*b) j = i * B a b j := by
    rcases t.2 with d|d
    · exact d
    · exact (split nz (by calc
        i * B 1 1 k = B 1 (i*1) k := by rw [fact 1 (i*1)]; ring
        _ = _ := d 1 1 k)).elim
  intro j a b
  have e : B a b j = a * B 1 b j :=
    forward_is_multiple ((ring B j).flip b) (fun x => f x b j) a
  have v : B 1 b j = b * B 1 1 j :=
    forward_is_multiple (ring B j 1) (fun x => d 1 x j) b
  rw [e,v]; ring

end Auditor253
