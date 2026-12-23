/-
name: APFAuditor_a_family_counted_by_a_held_rings_two_marks_one_knock_apart_has_the_product_as_its_number_and_three_knocks_apart_the_mirrored_product
title: A family counted by a held ring's two marks, one knock apart, has the product as its number; three knocks apart, the mirrored product
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 262 and 263, Closet branches auditor/262-e18ec1de and auditor/263-d26e65bc, 21 December 2026; private
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. On a held ring that is knocked, cell 7 shows what cell 3 showed one knock before.
 2. Count the second family with the sign of cell 3, and the same family one knock on with the sign of cell 7, side by
    side. The result is held, and its number is the product of the two numbers.
 3. With three knocks in place of one, it is the product with the first number mirrored.
 4. Both families have twice the product of the two lengths.
note: No multiplication of two occupants is used to make the family, nor record 243, the exchange or the shared turn. That the world takes one knock and not three is not shown. No supply of the family is claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_AHeldFamilyMadeFromTheTwoMarksOfOneHeldRing
import Theorems.Thm_APFAuditor_any_link_showing_the_same_ordered_marks_gives_the_same_pairing_and_a_mirrored_transfer_fails_the_sum_of_three_pairs
import Definitions.Def_APFAuditor_WhatTheOneHoldsCarriedAcrossTheOthersOwnHeldRing

set_option autoImplicit false

namespace Auditor262

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259

open APFOne.TheFamilyOnTheRing

theorem lag (r : St) (h : held r) : held (knock r) ∧ (knock r).2 7 = r.2 3 :=
  let p := a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter r h
  ⟨p.1,p.2.2⟩

theorem fixed {s : FamilyN 1} (h : settled s) : settled (advance s) := by
  intro c hc k
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  exact (lag (d k) (h d hd k)).1

theorem signedArm (b : Bool) {s : FamilyN 1} (h : settled s) :
    settled (arm b s) ∧ reading (arm b s) 0 = sign b * reading s 0 := by
  cases b
  · exact ⟨h, (one_mul _).symm⟩
  · refine ⟨fixed (fixed h), ?_⟩
    change reading ((advance s).map knockCtx) 0 = (-1 : G) * reading s 0
    rw [step _ (fixed h)]
    change quarter * reading (s.map knockCtx) 0 = _
    rw [step _ h, ← mul_assoc, show quarter * quarter = -1 by decide]

theorem delayed (b : Bool) {s : FamilyN 1} (h : settled s) :
    settled (delay b s) ∧ reading (delay b s) 0 = sign b * (quarter * reading s 0) := by
  have e := signedArm b (fixed h)
  have d : arm b (advance s) = delay b s := by cases b <;> rfl
  rw [d, show reading (advance s) 0 = _ from step s h 0] at e
  exact e

theorem add (s t : FamilyN 1) : reading (s ++ t) 0 = reading s 0 + reading t 0 := by
  unfold reading tallyN
  rw [List.map_append,List.sum_append,numN_add,Pi.add_apply]

theorem join {s t : FamilyN 1} (h : settled s) (e : settled t) : settled (s ++ t) := by
  intro c hc k
  exact (List.mem_append.mp hc).elim (fun v => h c v k) (fun v => e c v k)

theorem marks (c : CtxN 1) : reading [c] 0 = sign ((c 0).2 3) + sign ((c 0).2 7) * quarter := by
  unfold reading
  apply Zsqrtd.ext
  · rw [(numN_parts _ _).1]
    cases h : (c 0).2 3 <;> cases d : (c 0).2 7 <;> simp [tallyN,waysN,sign,quarter,h,d]
  · rw [(numN_parts _ _).2]
    cases h : (c 0).2 3 <;> cases d : (c 0).2 7 <;> simp [tallyN,waysN,sign,quarter,h,d]

theorem single (late : Bool) (c : CtxN 1) {s : FamilyN 1} (h : settled s) :
    settled (offer late c s) ∧
    reading (offer late c s) 0 = view late (reading [c] 0) * reading s 0 := by
  obtain ⟨hu,eu⟩ := signedArm ((c 0).2 3) h
  obtain ⟨hd,ed⟩ := delayed late h
  obtain ⟨hv,ev⟩ := signedArm ((c 0).2 7) hd
  refine ⟨join hu hv, ?_⟩
  unfold offer
  rw [add,eu,ev,ed,marks]
  cases late
  · simp only [view,sign,Bool.false_eq_true,if_false]
    ring
  · have sk : star quarter = -quarter := by decide
    have ss (b : Bool) : star (sign b) = sign b := by cases b <;> decide
    simp only [view,if_true,star_add,star_mul,ss,sk,show sign true = -1 by rfl]
    ring

theorem counted (late : Bool) (t : FamilyN 1) {s : FamilyN 1} (h : settled s) :
    settled (family late t s) ∧
    reading (family late t s) 0 = view late (reading t 0) * reading s 0 := by
  induction t with
  | nil =>
    have zero : reading ([] : FamilyN 1) 0 = 0 := by simp [reading,tallyN,numN_zero]
    constructor
    · intro c hc; cases hc
    · change reading ([] : FamilyN 1) 0 = view late (reading [] 0) * _
      simp [zero,view]
  | cons c t ih =>
    obtain ⟨hc,ec⟩ := single late c h
    change settled (offer late c s ++ family late t s) ∧
      reading (offer late c s ++ family late t s) 0 = view late (reading ([c] ++ t) 0) * _
    refine ⟨join hc ih.1, ?_⟩
    rw [add,ec,ih.2,add]
    cases late <;> simp [view,add_mul]

theorem size (b : Bool) (t s : FamilyN 1) :
    (family b t s).length = 2 * t.length * s.length := by
  induction t with
  | nil => simp [family]
  | cons c t ih =>
    change (offer b c s ++ family b t s).length = _
    rw [List.length_append,ih]
    have a (d : Bool) (v : FamilyN 1) : (arm d v).length = v.length := by
      cases d <;> simp [arm,advance]
    have dl : (delay b s).length = s.length := by cases b <;> simp [delay,advance]
    rw [offer,List.length_append,a,a,dl,List.length_cons]
    ring

end Auditor262
