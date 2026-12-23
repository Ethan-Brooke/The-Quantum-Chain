/-
name: APFAuditor_for_a_reading_of_one_raw_block_that_adds_and_reaches_every_number_both_turned_give_a_half_turn_exactly_when_the_firsts_turn_acts_on_it_and_the_two_agree_at_one_pair
title: For a reading of one raw block that adds and reaches every number, both turned give a half turn exactly when the first's turn acts on it and the two agree at one pair
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 243, 21 December 2026, Closet auditor/243, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. A field name is written as on the tree. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. half_iff: both turned give a half turn exactly when the two turns do the same.
 2. fromOne: if equal readings stay equal under the first's turn, agreement at one pair is agreement everywhere.
 3. rep, classes: then the reading is fixed by the product, and two blocks read alike exactly when their products agree.
 4. criterion: the two conditions together.
note: That equal readings stay equal under a member's turn is a premise. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AReadingOfOneRawBlockOnWhichATurnActsAndTheTwoTurnsAgree
import Theorems.Thm_APFSib_one_sense_at_the_joint_reads_exactly_the_products_and_leaves_the_hand_open_and_forward_knocks_fix_it
import Definitions.Def_APFSib_AJointOnWhichBothKnocksTurnBackward

set_option autoImplicit false

namespace Auditor.Joint243

open Builder.Orient572 Sib.Orient641

/-- No matrix, plane surjectivity or designated forward turn is needed here. -/
theorem half_iff (F : Raw →+ Plane) : Half F ↔ Shared F := by
  constructor
  · intro h x
    have e := h (knock2 x)
    rw [knock2_twice, show knock1 (-x) = -knock1 x by
      obtain ⟨a,b,c,d⟩ := x; simp [knock1], map_neg] at e
    exact neg_injective e
  · intro h x
    rw [h (knock2 x), knock2_twice, map_neg]

/-- If the first knock descends, comparison at a single raw basis pair suffices.
    This does not assume a chart, a sign for that turn, or even a second action. -/
theorem fromOne (F : Raw →+ Plane) (ha : Acts F knock1) (hu : AtUnit F) : Shared F := by
  have k := ha _ _ hu
  rw [knock1_twice, map_neg] at k
  let e2 : Raw := (0,0,1,0)
  let e3 : Raw := (0,0,0,1)
  have b : F e2 = F e1 := by
    have t : knock1 e0 = e2 := by simp [e0,e2,knock1]
    have u : knock2 e0 = e1 := by simp [e0,e1,knock2]
    unfold AtUnit at hu
    rwa [t,u] at hu
  have d : F e3 = -F e0 := by
    have t : knock1 (knock2 e0) = e3 := by simp [e0,e3,knock1,knock2]
    rw [t] at k
    exact k.symm
  have form (x : Raw) : F x = (prodR x).1 • F e0 + (prodR x).2 • F e1 := by
    obtain ⟨p,q,r,s⟩ := x
    have dec : (p,q,r,s) = p • e0 + q • e1 + r • e2 + s • e3 := by
      simp [e0,e1,e2,e3]
    conv => lhs; rw [dec]
    simp only [map_add, map_zsmul, b, d, prodR, sub_smul, add_smul, smul_neg]
    abel
  intro x
  rw [form, form (knock2 x), (prodR_knocks x).1, (prodR_knocks x).2]

/-- Each arbitrary raw block differs from its product representative by a
    difference of the two knock images, integrally, with no division by two. -/
theorem rep (F : Raw →+ Plane) (h : Shared F) (x : Raw) : F x = F (lift (prodR x)) := by
  let z : Raw := (x.2.2.1,x.2.2.2,0,0)
  have e : x - lift (prodR x) = knock1 z - knock2 z := by
    obtain ⟨a,b,c,d⟩ := x
    simp [lift,prodR,knock1,knock2,z]
  apply sub_eq_zero.mp
  rw [← map_sub,e,map_sub,h z,sub_self]

/-- Two spanning images make equality of products both necessary and sufficient. -/
theorem classes (F : Raw →+ Plane) (onto : Function.Surjective F) (h : Shared F) (x y : Raw) :
    F x = F y ↔ prodR x = prodR y := by
  have form (r : Raw) : F r = (prodR r).1 • F e0 + (prodR r).2 • F e1 := by
    rw [rep F h r,lift_eq,map_add,map_zsmul,map_zsmul]
  refine ⟨fun eq => ?_,fun e => by rw [rep F h x,rep F h y,e]⟩
  let z := x-y
  have hz : F z = 0 := by simp [z,eq]
  -- If a nonzero linear relation remains, both columns lie on one line.
  -- Test against two actual preimages of the unit basis.
  have vanish (r : Raw) :
      (prodR z).1 * (F r).1 = ((prodR r).2 * (prodR z).1 - (prodR r).1 * (prodR z).2) * (F e1).1 ∧
      (prodR z).1 * (F r).2 = ((prodR r).2 * (prodR z).1 - (prodR r).1 * (prodR z).2) * (F e1).2 ∧
      (prodR z).2 * (F r).1 = ((prodR r).1 * (prodR z).2 - (prodR r).2 * (prodR z).1) * (F e0).1 ∧
      (prodR z).2 * (F r).2 = ((prodR r).1 * (prodR z).2 - (prodR r).2 * (prodR z).1) * (F e0).2 := by
    rw [form z] at hz
    rw [form r]
    have a := congrArg Prod.fst hz
    have b := congrArg Prod.snd hz
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      Prod.fst_zero,Prod.snd_zero] at a b ⊢
    refine ⟨?_,?_,?_,?_⟩
    · linear_combination (prodR r).1 * a
    · linear_combination (prodR r).1 * b
    · linear_combination (prodR r).2 * a
    · linear_combination (prodR r).2 * b
  obtain ⟨u,hu⟩ := onto (1,0)
  obtain ⟨v,hv⟩ := onto (0,1)
  have a := vanish u
  have b := vanish v
  rw [hu] at a
  rw [hv] at b
  simp only [mul_one,mul_zero] at a b
  have line (i p q r s : ℤ) (h1 : i=p*r) (h2 : 0=p*s) (_h3 : 0=q*r) (h4 : i=q*s) : i=0 := by
    have e : i*i=0 := by calc
      i*i = (p*r)*(q*s) := congrArg₂ (· * ·) h1 h4
      _ = (p*s)*(q*r) := by ring
      _ = 0 := by rw [← h2,zero_mul]
    exact (mul_eq_zero.mp e).elim id id
  have zz : prodR z = 0 := Prod.ext
    (line _ _ _ _ _ a.1 a.2.1 b.1 b.2.1)
    (line _ _ _ _ _ a.2.2.1 a.2.2.2 b.2.2.1 b.2.2.2)
  rw [show z = x-y from rfl,prodR_sub,sub_eq_zero] at zz
  exact zz

theorem criterion (F : Raw →+ Plane) (onto : Function.Surjective F) :
    Half F ↔ Acts F knock1 ∧ AtUnit F := by
  rw [half_iff]
  constructor
  · intro h
    refine ⟨?_,h e0⟩
    intro x y e
    apply (classes F onto h _ _).mpr
    rw [(prodR_knocks x).1,(prodR_knocks y).1,(classes F onto h x y).mp e]
  · exact fun e => fromOne F e.1 e.2

end Auditor.Joint243
