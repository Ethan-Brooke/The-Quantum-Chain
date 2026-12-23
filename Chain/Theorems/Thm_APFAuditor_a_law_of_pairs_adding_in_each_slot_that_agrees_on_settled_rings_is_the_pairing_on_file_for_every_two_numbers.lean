/-
name: APFAuditor_a_law_of_pairs_adding_in_each_slot_that_agrees_on_settled_rings_is_the_pairing_on_file_for_every_two_numbers
title: A law of pairs that adds in each slot and agrees on settled rings is the pairing on file, for every two numbers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 259 and 260, Closet branch auditor/260-b91513ac, 21 December 2026; private research, carried under
 record 196. Definitions are placed apart from theorems and imports pointed at the rows. No statement is changed.
status: PROVED (standard axioms).
statement: in words.
 1. The product law agrees with record 243's reading on settled rings, and it is the only law adding in each slot that does.
 2. So any such law is unchanged by changing the two over, but for ring names, and a turn of either is a turn of it.
 3. For all numbers it is the tree's pairOf. No tally is supposed for each number.
 4. The restriction to a ring is the builder's ringOf, and P6's action is needed only at the carrier and value used.
note: It compares a reading with the formula on file. It makes no arbitrary number a family of held rings.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFAuditor_a_map_adding_in_each_slot_is_fixed_by_its_values_on_single_settled_contexts
import Theorems.Thm_APFBuilder_with_a_link_that_carries_what_the_one_occupant_holds_the_joint_is_the_product_and_the_pairing_on_file_and_from_the_far_end_the_two_are_opposite
import Theorems.Thm_APFBuilder_with_the_first_occupants_own_held_ring_as_the_thing_crossed_no_link_need_be_supplied_and_the_numbers_are_the_same_with_the_two_changed_over

set_option autoImplicit false

namespace Auditor260

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259

variable {n m : ℕ}

theorem extensionFits : Fits (extend : Law n m) := by
  intro c d _ _ k j
  exact (value [c] [d] k j).symm

theorem unique (f : Law n m) (h : Fits f) (k : Fin n) (j : Fin m)
    (u : Fin n → G) (v : Fin m → G) : f k j u v = u k * v j := by
  change f k j u v = extend k j u v
  apply determinedPair
  intro c d hc hd
  exact (h c d hc hd k j).trans (extensionFits c d hc hd k j).symm

theorem extendExchange (f : Law n m) (g : Law m n) (h : Fits f) (e : Fits g)
    (u : Fin n → G) (v : Fin m → G) (k : Fin n) (j : Fin m) :
    f k j u v = g j k v u := by
  rw [unique _ h,unique _ e,mul_comm]

theorem extendTurn (f : Law n m) (h : Fits f) (u : Fin n → G) (v : Fin m → G)
    (k : Fin n) (j : Fin m) :
    f k j (fun a => quarter * u a) v = quarter * f k j u v ∧
    f k j u (fun a => quarter * v a) = quarter * f k j u v := by
  simp only [unique _ h]
  constructor <;> ring

theorem ring598 (s : FamilyN n) (k : Fin n) :
    tallyN (atRing s k) = Builder.OwnRing598.ringOf (tallyN s) k := by
  funext v
  obtain ⟨j,x,y⟩ := v
  rw [Subsingleton.elim j 0]
  exact sameCounts s k x y

/-- Compare with Builder's arbitrary action only where that action
    is specified on this actual carrier and the incoming value. -/
theorem atCut598 (s : FamilyN n) (t : FamilyN m) (k : Fin n) (j : Fin m)
    (cross : (WayN 1 → ℤ) → G → G)
    (act : cross (tallyN (atRing s k)) (reading t j) =
      reading (atRing s k) 0 * reading t j) :
    Builder.OwnRing598.together cross (tallyN s) (tallyN t) k j = answer s t k j := by
  unfold Builder.OwnRing598.together
  rw [← ring598]
  exact act

open APFPaper6.TurnRule3 APFPaper6.TwoWays Builder.CarriedAcross596 in
/-- The last comparison has no hS or hT, and no parity restriction.
    It does not make an arbitrary Num4 into a family of held rings. -/
theorem agreesWithPairOf (f : Law 2 2) (h : Fits f) (a b : Num4) :
    (fun k j => f k j (part a) (part b)) = jpart (pairOf a b) := by
  funext k j
  rw [unique _ h]
  fin_cases k <;> fin_cases j <;> apply Zsqrtd.ext <;> simp [jpart,part,pairOf,cmul] <;> ring

end Auditor260
