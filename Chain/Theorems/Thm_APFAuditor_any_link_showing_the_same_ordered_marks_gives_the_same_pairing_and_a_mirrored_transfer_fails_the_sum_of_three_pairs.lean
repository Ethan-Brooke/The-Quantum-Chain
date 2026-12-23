/-
name: APFAuditor_any_link_showing_the_same_ordered_marks_gives_the_same_pairing_and_a_mirrored_transfer_fails_the_sum_of_three_pairs
title: Any link that shows the same ordered marks gives the same pairing, and a mirrored transfer fails the sum of three pairs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 259 and 260, Closet branch auditor/260-b91513ac, 21 December 2026; private research, carried under
 record 196. Definitions are placed apart from theorems and imports pointed at the rows. No statement is changed.
status: PROVED (standard axioms).
statement: in words.
 1. A carrier that shows a ring's ordered marks with their multiplicities, in any order, reads as the same number.
 2. With P6's action at just the two crossings used, such links give one number whichever of the two is carried.
 3. On an actual settled ring and its knock, the sums (a,a)+(b,b)+(a,b) and (a,a)+(b,b)+(b,a) are both -2.
 4. Control: with the first number mirrored they are 4+2i and 4-2i.
note: The numbers are evaluations. No swap is performed and no sum of three is prepared or let through.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFAuditor_with_pairs_read_as_carried_across_the_others_own_held_ring_changing_the_two_over_changes_only_ring_names_and_a_turn_of_either_is_a_turn_of_the_joint

set_option autoImplicit false

namespace Auditor259

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing

theorem countMarks (s : FamilyN 1) (x y : Bool) :
    tallyN s (0,x,y) = ((s.map (fun c => markPair (c 0))).count (x,y) : ℤ) := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    rw [tallyN_cons,Pi.add_apply,ih,List.map_cons,List.count_cons]
    by_cases h : markPair (c 0) = (x,y)
    · have k : (c 0).2 3 = x ∧ (c 0).2 7 = y := Prod.mk.inj h
      simp [h,waysN,k,add_comm]
    · have k : ¬ ((c 0).2 3 = x ∧ (c 0).2 7 = y) := fun e => h (Prod.ext e.1 e.2)
      simp [waysN,k,h]

theorem literal {n : ℕ} (s : FamilyN n) (k : Fin n) : presents s k (atRing s k) := by
  unfold presents atRing
  rw [List.map_map]
  exact List.Perm.refl _

theorem presented {n : ℕ} (s : FamilyN n) (k : Fin n) (p : FamilyN 1)
    (h : presents s k p) : reading p 0 = reading s k := by
  have v := h.trans (literal s k).symm
  rw [← ownNumber s k]
  unfold reading numN
  apply Finset.sum_congr rfl
  rintro ⟨x,y⟩ _
  rw [countMarks,countMarks,v.count_eq]

/-- P6 only on the two particular crossings used. An external link need
    only show the original multiset of ordered marks. -/
theorem externalLink {n m : ℕ} (s : FamilyN n) (t : FamilyN m) (k : Fin n) (j : Fin m)
    (p q : FamilyN 1) (hp : presents s k p) (hq : presents t j q)
    (f g : G → G) (hf : f (reading t j) = reading p 0 * reading t j)
    (hg : g (reading s k) = reading q 0 * reading s k) :
    f (reading t j) = g (reading s k) := by
  rw [hf,hg,presented s k p hp,presented t j q hq,mul_comm]

theorem originalCuts : settled A ∧ settled D ∧ reading A 0 = ⟨1,1⟩ ∧
    reading D 0 = ⟨-1,1⟩ := by
  have a : held base := by unfold held; decide
  have d : held (knock base) := by unfold held; decide
  refine ⟨?_,?_,?_,?_⟩
  · intro c hc k
    simp only [A,List.mem_singleton] at hc
    subst c; exact a
  · intro c hc k
    simp only [D,A,List.map_cons,List.map_nil,List.mem_singleton] at hc
    subst c; exact d
  · unfold reading
    apply Zsqrtd.ext
    · rw [(numN_parts _ _).1]; decide
    · rw [(numN_parts _ _).2]; decide
  · unfold reading
    apply Zsqrtd.ext
    · rw [(numN_parts _ _).1]; decide
    · rw [(numN_parts _ _).2]; decide

/-- Realize the numerical test directly on the two settled inputs.
    Neither an operated swap nor the admission of a three-term supply
    follows from this evaluation. -/
theorem measuredNumbers :
    whole [(A,A),(D,D),(A,D)] 0 0 = ⟨-2,0⟩ ∧
    whole [(A,A),(D,D),(D,A)] 0 0 = ⟨-2,0⟩ := by
  simp only [whole,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    value,originalCuts.2.2.1,originalCuts.2.2.2]
  decide

theorem mirrorControl :
    reflect A A + reflect D D + reflect A D = ⟨4,2⟩ ∧
    reflect A A + reflect D D + reflect D A = ⟨4,-2⟩ := by
  simp only [reflect,originalCuts.2.2.1,originalCuts.2.2.2]
  decide

end Auditor259
