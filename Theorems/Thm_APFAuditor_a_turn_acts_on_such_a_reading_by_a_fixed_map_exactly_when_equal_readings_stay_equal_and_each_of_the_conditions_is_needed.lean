/-
name: APFAuditor_a_turn_acts_on_such_a_reading_by_a_fixed_map_exactly_when_equal_readings_stay_equal_and_each_of_the_conditions_is_needed
title: A turn acts on such a reading by a fixed map exactly when equal readings stay equal, and each of the conditions is needed
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 243, 21 December 2026, Closet auditor/243, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. A field name is written as on the tree. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. matrix_iff: the fixed linear map comes free from adding and reaching every number.
 2. builder_iff: so builder 572's two conditions on the two maps are together record 235's half turn.
 3. unitInsufficient: agreement at one pair alone does not do. stretchFails: the first's turn alone does not carry the second's. mirrorControl: with both turns acting, the mirror fails only the agreement.
note: The three readings are controls. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_ThreeReadingsOfOneRawBlockThatEachFailOneCondition
import Theorems.Thm_APFAuditor_for_a_reading_of_one_raw_block_that_adds_and_reaches_every_number_both_turned_give_a_half_turn_exactly_when_the_firsts_turn_acts_on_it_and_the_two_agree_at_one_pair
import Definitions.Def_APFAuditor_AReadingOfOneRawBlockOnWhichATurnActsAndTheTwoTurnsAgree

set_option autoImplicit false

namespace Auditor.Joint243

open Builder.Orient572 Sib.Orient641

/-- Given an additive surjection, the matrix in 572(b) comes for free exactly
    when equal answers stay equal under that knock. -/
theorem matrix_iff (F : Raw →+ Plane) (onto : Function.Surjective F)
    (k : Raw → Raw) (ka : ∀ x y, k (x+y) = k x + k y) :
    Acts F k ↔ ∃ T : Lin, ∀ x, F (k x) = T.app (F x) := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := onto (1,0)
    obtain ⟨v,hv⟩ := onto (0,1)
    let K : Raw →+ Raw := AddMonoidHom.mk' k ka
    refine ⟨⟨(F (K u)).1, (F (K v)).1, (F (K u)).2, (F (K v)).2⟩,?_⟩
    intro x
    have e : F x = F ((F x).1 • u + (F x).2 • v) := by
      rw [map_add,map_zsmul,map_zsmul,hu,hv]
      simp
    rw [h _ _ e]
    change F (K ((F x).1 • u + (F x).2 • v)) = _
    rw [map_add,map_zsmul,map_zsmul,map_add,map_zsmul,map_zsmul]
    ext <;> simp [Lin.app,mul_comm]
  · rintro ⟨T,h⟩ x y e
    rw [h x,h y,e]

/-- On Builder's (a), the content of (b) and (c) together is exactly the
    simultaneous half-turn equation of record 235, even without hR1. -/
theorem builder_iff (F : Raw →+ Plane) (onto : Function.Surjective F) :
    (∃ J : Joint, J.F = F ∧ 0 < J.T.c * J.V.c) ↔ Half F := by
  constructor
  · rintro ⟨J,rfl,h⟩
    exact (half_iff J.F).mpr (one_sense_is_the_product J h).1
  · intro h
    obtain ⟨T,ht⟩ := (matrix_iff F onto knock1 knock1_add).mp ((criterion F onto).mp h).1
    have u (x : Raw) : F (knock2 x) = T.app (F x) :=
      (((half_iff F).mp h) x).symm.trans (ht x)
    let J : Joint := ⟨F,onto,T,T,ht,u⟩
    have nz : T.c ≠ 0 := Lin.sense_ne_zero J.T_quarter
    exact ⟨J,rfl,mul_self_pos.mpr nz⟩

theorem unitInsufficient : Function.Surjective partialRead ∧ AtUnit partialRead ∧
    ¬ Acts partialRead knock1 ∧ ¬ Shared partialRead := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨x,y⟩; exact ⟨(x,y,0,0),by simp [partialRead]⟩
  · unfold AtUnit
    simp [partialRead,knock1,knock2,e0]
  · intro h
    have t := h (0,0,0,1) (0,0,0,0) (by simp [partialRead])
    norm_num [partialRead,knock1] at t
  · intro h
    have t := h (0,1,0,0)
    norm_num [partialRead,knock1,knock2] at t

theorem stretchFails : Function.Surjective stretch ∧ Acts stretch knock1 ∧
    stretch (2,0,0,1) = 0 ∧ stretch (knock2 (2,0,0,1)) = (0,3) ∧
    ¬ Acts stretch knock2 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro ⟨x,y⟩; exact ⟨(x,0,y,0),by simp [stretch]⟩
  · have k (x : Raw) : stretch (knock1 x) = turn (stretch x) := by
      rcases x with ⟨a,b,c,d⟩
      simp [stretch,knock1,turn]
      constructor <;> ring
    intro x y e
    rw [k x,k y,e]
  · norm_num [stretch]
  · norm_num [stretch,knock2]
  · intro h
    have t := h (2,0,0,1) (0,0,0,0) (by norm_num [stretch])
    norm_num [stretch,knock2] at t

theorem mirrorControl : Function.Surjective mirrored ∧ Acts mirrored knock1 ∧
    Acts mirrored knock2 ∧ ¬ AtUnit mirrored := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨x,y⟩; exact ⟨(x,0,y,0),by simp [mirrored,conjR]⟩
  · intro x y h
    change conjR x = conjR y at h
    exact (conjR_knocks x).1.trans ((congrArg turn h).trans (conjR_knocks y).1.symm)
  · intro x y h
    change conjR x = conjR y at h
    exact (conjR_knocks x).2.trans
      ((congrArg (fun z => -turn z) h).trans (conjR_knocks y).2.symm)
  · intro h
    unfold AtUnit at h
    norm_num [mirrored,conjR,e0,knock1,knock2] at h

end Auditor.Joint243
