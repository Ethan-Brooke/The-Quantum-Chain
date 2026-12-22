/-
name: APFSib_one_sense_at_the_joint_reads_exactly_the_products_and_leaves_the_hand_open_and_forward_knocks_fix_it
title: One sense at the joint reads exactly the products and leaves the hand open, and forward knocks fix it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. In one sense, the joint reads two raw blocks alike exactly when their products agree.
 2. One sense is met by a joint on which each knock turns the plane backward: the hand is left open.
 3. If each knock turns the joint forward, it is a unit times the product.
note: The premises are record 238's clause, relative or forward. Neither is derived. One letter differs from the research file: a map or a type named by a single capital there is V here, for the gate's rule. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AJointOnWhichBothKnocksTurnBackward
import Theorems.Thm_APFBuilder_a_joint_of_one_raw_block_read_onto_one_plane_takes_the_two_knocks_as_one_turn_or_as_opposite_turns_and_is_the_product_or_the_conjugate
import Definitions.Def_APFBuilder_OneRawBlockOfTwoMembersTheTwoKnocksTheTwoReadingsAndAJointOntoOnePlane

set_option autoImplicit false

namespace Sib.Orient641

open Builder.Orient572 Builder.Orient572.Lin

theorem prodR_lift (v : Plane) : prodR (lift v) = v := by
  obtain ⟨v1, v2⟩ := v; simp [prodR, lift]

theorem lift_eq (v : Plane) : lift v = v.1 • e0 + v.2 • e1 := by
  obtain ⟨v1, v2⟩ := v
  simp [lift, e0, e1]

/-- Under one sense the joint is read through the product: its value at `x` is fixed by the
product reading of `x` and the joint's values at the two unit raw joints. -/
theorem F_eq (J : Joint) (hsense : 0 < J.T.c * J.V.c) (x : Raw) :
    J.F x = (prodR x).1 • J.F e0 + (prodR x).2 • J.F e1 := by
  have h := (one_sense_is_the_product J hsense).2 x (lift (prodR x)) (prodR_lift _).symm
  rw [h, lift_eq, map_add, map_zsmul, map_zsmul]

/-- **1. Nothing more.** Under one sense, the joint reads two raw joints alike exactly when their
products agree. -/
theorem one_sense_nothing_more (J : Joint) (hsense : 0 < J.T.c * J.V.c) (x y : Raw) :
    J.F x = J.F y ↔ prodR x = prodR y := by
  refine ⟨fun hxy => ?_, (one_sense_is_the_product J hsense).2 x y⟩
  set a := J.F e0 with ha
  set b := J.F e1 with hb
  obtain ⟨xu, hu⟩ := J.onto (1, 0)
  obtain ⟨xw, hw⟩ := J.onto (0, 1)
  rw [F_eq J hsense] at hu hw
  have hz : J.F (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  rw [F_eq J hsense] at hz
  set z := prodR (x - y) with hzdef
  set u := prodR xu
  set w := prodR xw
  have hu1 := congrArg Prod.fst hu
  have hu2 := congrArg Prod.snd hu
  have hw1 := congrArg Prod.fst hw
  have hw2 := congrArg Prod.snd hw
  have hz' := congrArg Prod.fst hz
  have hz'' := congrArg Prod.snd hz
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at hz' hz'' hu1 hu2 hw1 hw2
  -- The joint's matrix has an inverse, so its determinant D is a unit.
  have hD : (a.1 * b.2 - b.1 * a.2) * (u.1 * w.2 - u.2 * w.1) = 1 := by
    linear_combination (w.1 * a.2 + w.2 * b.2) * hu1 + hw2 - (u.1 * a.2 + u.2 * b.2) * hw1
  have z1 : z.1 = 0 := by
    linear_combination (-z.1) * hD
      + (u.1 * w.2 - u.2 * w.1) * (b.2 * hz' - b.1 * hz'')
  have z2 : z.2 = 0 := by
    linear_combination (-z.2) * hD
      + (u.1 * w.2 - u.2 * w.1) * (a.1 * hz'' - a.2 * hz')
  have h0 : z = 0 := Prod.ext z1 z2
  rw [hzdef, prodR_sub, sub_eq_zero] at h0
  exact h0

/-- **2.** 572's one sense holds on `backward`, and there each knock turns the plane by the
reverse of the plane's own quarter turn. One sense makes the turn shared, and says nothing of its
hand. -/
theorem one_sense_leaves_the_hand :
    0 < backward.T.c * backward.V.c ∧ backward.T = turnLin.neg ∧ backward.V = turnLin.neg ∧
      turnLin.neg ≠ turnLin ∧
      ∀ x, backward.F x = ((prodR x).1, -(prodR x).2) := by
  refine ⟨by decide, rfl, rfl, ?_, ?_⟩
  · intro h
    have := congrArg Lin.c h
    simp [turnLin, Lin.neg] at this
  rintro ⟨x0, x1, x2, x3⟩
  simp [backward, conjProd, prodR]

/-- **3.** If each knock turns the joint forward, by the plane's own quarter turn, the joint is a
unit `c` (size one: `1`, `-1`, `i` or `-i`) times the product. -/
theorem forward_fixes_the_hand (J : Joint) (hT : J.T = turnLin) (hU : J.V = turnLin) :
    ∃ c : Plane, c.1 ^ 2 + c.2 ^ 2 = 1 ∧
      ∀ x, J.F x = (c.1 * (prodR x).1 - c.2 * (prodR x).2,
                    c.1 * (prodR x).2 + c.2 * (prodR x).1) := by
  have hsense : 0 < J.T.c * J.V.c := by rw [hT, hU]; decide
  set c := J.F e0 with hc
  have h1 : J.F e1 = (-c.2, c.1) := by
    have k : knock2 e0 = e1 := by simp [knock2, e0, e1]
    rw [← k, J.second, hU, turnLin_app, ← hc]
    rfl
  have hx : ∀ x, J.F x = (c.1 * (prodR x).1 - c.2 * (prodR x).2,
                          c.1 * (prodR x).2 + c.2 * (prodR x).1) := by
    intro x
    rw [F_eq J hsense, h1, ← hc]
    obtain ⟨p1, p2⟩ := prodR x
    obtain ⟨c1, c2⟩ := c
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    constructor <;> ring
  refine ⟨c, ?_, hx⟩
  obtain ⟨x1, hx1⟩ := J.onto (1, 0)
  rw [hx] at hx1
  simp only [Prod.mk.injEq] at hx1
  obtain ⟨e1', e2'⟩ := hx1
  set p := prodR x1
  have hn : (c.1 ^ 2 + c.2 ^ 2) * (p.1 ^ 2 + p.2 ^ 2) = 1 := by
    linear_combination (c.1 * p.1 - c.2 * p.2 + 1) * e1' + (c.1 * p.2 + c.2 * p.1) * e2'
  exact Int.eq_one_of_mul_eq_one_right (by positivity) hn

end Sib.Orient641
