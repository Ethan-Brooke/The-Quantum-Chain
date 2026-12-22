/-
name: APFBuilder_a_joint_of_one_raw_block_read_onto_one_plane_takes_the_two_knocks_as_one_turn_or_as_opposite_turns_and_is_the_product_or_the_conjugate
title: A joint of one raw block read onto one plane takes the two knocks as one turn or as opposite turns, and is the product or the conjugate
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/571 to builder/595 (MSG builder 571 to 595), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. On the raw block each member's knock done twice reverses the whole; the two knocks commute and are different maps.
 2. The product reading takes both as one turn, the conjugate as opposite turns; the two readings together lose nothing.
 3. Quarter turns of a plane that commute are equal or opposite.
 4. A joint that adds, is onto the plane, and is moved by each knock by a fixed map: in one sense it cannot tell which
    member turned and reads alike whatever has one product; in opposite senses, whatever has one conjugate reading.
note: One block. That the knocks act on the joint in one sense is record 238, inside P10; it is not derived here. One letter differs from the research file: a map or a type named by a single capital there is V here, for the gate's rule. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_OneRawBlockOfTwoMembersTheTwoKnocksTheTwoReadingsAndAJointOntoOnePlane

set_option autoImplicit false

namespace Builder.Orient572

theorem knock1_raw (p q r s : ℤ) : knock1 (raw p q r s) = raw (-q) p r s := by
  simp [knock1, raw]

theorem knock2_raw (p q r s : ℤ) : knock2 (raw p q r s) = raw p q (-s) r := by
  simp [knock2, raw]

theorem prodR_raw (p q r s : ℤ) : prodR (raw p q r s) = (p * r - q * s, p * s + q * r) := rfl

theorem conjR_raw (p q r s : ℤ) : conjR (raw p q r s) = (p * r + q * s, q * r - p * s) := rfl

/-- Each member's knock, done twice, reverses the whole raw joint: a quarter turn of the whole. -/
theorem knock1_twice (x : Raw) : knock1 (knock1 x) = -x := by
  obtain ⟨x0, x1, x2, x3⟩ := x; simp [knock1]

theorem knock2_twice (x : Raw) : knock2 (knock2 x) = -x := by
  obtain ⟨x0, x1, x2, x3⟩ := x; simp [knock2]

theorem knocks_commute (x : Raw) : knock1 (knock2 x) = knock2 (knock1 x) := by
  obtain ⟨x0, x1, x2, x3⟩ := x; simp [knock1, knock2]

theorem knock1_add (x y : Raw) : knock1 (x + y) = knock1 x + knock1 y := by
  obtain ⟨x0, x1, x2, x3⟩ := x; obtain ⟨y0, y1, y2, y3⟩ := y
  simp only [knock1, Prod.mk_add_mk, neg_add]

theorem knock2_add (x y : Raw) : knock2 (x + y) = knock2 x + knock2 y := by
  obtain ⟨x0, x1, x2, x3⟩ := x; obtain ⟨y0, y1, y2, y3⟩ := y
  simp only [knock2, Prod.mk_add_mk, neg_add]

/-- The two knocks are different maps, and neither is the other's reverse. -/
theorem knocks_differ :
    knock1 (1, 0, 0, 0) ≠ knock2 (1, 0, 0, 0) ∧ knock1 (1, 0, 0, 0) ≠ -knock2 (1, 0, 0, 0) := by
  simp [knock1, knock2]

/-- On the product sheet the two knocks are one turn; on the conjugate sheet they are opposite. -/
theorem prodR_knocks (x : Raw) : prodR (knock1 x) = turn (prodR x) ∧ prodR (knock2 x) = turn (prodR x) := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  refine ⟨?_, ?_⟩ <;> simp only [prodR, knock1, knock2, turn] <;> ext <;> ring

theorem conjR_knocks (x : Raw) :
    conjR (knock1 x) = turn (conjR x) ∧ conjR (knock2 x) = -turn (conjR x) := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  refine ⟨?_, ?_⟩ <;> simp only [conjR, knock1, knock2, turn, Prod.neg_mk] <;> ext <;> ring

/-- The raw joint is both sheets: the two readings together lose nothing. -/
theorem both_sheets (x y : Raw) (hp : prodR x = prodR y) (hc : conjR x = conjR y) : x = y := by
  obtain ⟨x0, x1, x2, x3⟩ := x; obtain ⟨y0, y1, y2, y3⟩ := y
  simp only [prodR, conjR, Prod.mk.injEq] at hp hc
  obtain ⟨h1, h2⟩ := hp; obtain ⟨h3, h4⟩ := hc
  have e0 : x0 = y0 := by linarith
  have e3 : x3 = y3 := by linarith
  have e1 : x1 = y1 := by linarith
  have e2 : x2 = y2 := by linarith
  simp [e0, e1, e2, e3]

/-- Where the product reads nought, the two knocks are opposite: that is the conjugate sheet. -/
theorem opposite_where_prodR_zero (z : Raw) (h : prodR z = 0) : knock1 z = -knock2 z := by
  obtain ⟨z0, z1, z2, z3⟩ := z
  simp only [prodR, Prod.mk_eq_zero, sub_eq_zero] at h
  obtain ⟨h1, h2⟩ := h
  have e : z2 = -z1 := by linarith
  subst h1; subst e
  simp [knock1, knock2]

/-- Where the conjugate reads nought, the two knocks agree: that is the product sheet. -/
theorem equal_where_conjR_zero (z : Raw) (h : conjR z = 0) : knock1 z = knock2 z := by
  obtain ⟨z0, z1, z2, z3⟩ := z
  simp only [conjR, Prod.mk_eq_zero, sub_eq_zero] at h
  obtain ⟨h1, h2⟩ := h
  have e : z3 = -z0 := by linarith
  subst h2; subst e
  simp [knock1, knock2]

theorem prodR_sub (x y : Raw) : prodR (x - y) = prodR x - prodR y := by
  obtain ⟨x0, x1, x2, x3⟩ := x; obtain ⟨y0, y1, y2, y3⟩ := y
  simp only [prodR, Prod.mk_sub_mk]; ext <;> ring

theorem conjR_sub (x y : Raw) : conjR (x - y) = conjR x - conjR y := by
  obtain ⟨x0, x1, x2, x3⟩ := x; obtain ⟨y0, y1, y2, y3⟩ := y
  simp only [conjR, Prod.mk_sub_mk]; ext <;> ring

namespace Lin

@[simp] theorem app_mk (T : Lin) (v1 v2 : ℤ) :
    T.app (v1, v2) = (T.a * v1 + T.b * v2, T.c * v1 + T.d * v2) := rfl

theorem app_zero (T : Lin) : T.app 0 = 0 := by
  simp only [app, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, Prod.mk_zero_zero]

theorem quarter_eqs {T : Lin} (h : T.IsQuarter) :
    T.a * T.a + T.b * T.c = -1 ∧ T.c * (T.a + T.d) = 0 ∧ T.b * (T.a + T.d) = 0 ∧
      T.b * T.c + T.d * T.d = -1 := by
  have h1 := h (1, 0); have h2 := h (0, 1)
  simp only [app_mk, mul_one, mul_zero, add_zero, zero_add, Prod.neg_mk, neg_zero,
    Prod.mk.injEq] at h1 h2
  obtain ⟨h1a, h1b⟩ := h1; obtain ⟨h2a, h2b⟩ := h2
  refine ⟨h1a, ?_, ?_, by linear_combination h2b⟩
  · linear_combination h1b
  · linear_combination h2a

/-- **The sense is never nought.** For a quarter turn, the lower-left entry is not zero: it says
whether `(1, 0)` turns up or down. -/
theorem sense_ne_zero {T : Lin} (h : T.IsQuarter) : T.c ≠ 0 := by
  intro hc
  have e := (quarter_eqs h).1
  rw [hc, mul_zero, add_zero] at e
  nlinarith [mul_self_nonneg T.a]

theorem b_ne_zero {T : Lin} (h : T.IsQuarter) : T.b ≠ 0 := by
  intro hb
  have e := (quarter_eqs h).1
  rw [hb, zero_mul, add_zero] at e
  nlinarith [mul_self_nonneg T.a]

theorem trace_zero {T : Lin} (h : T.IsQuarter) : T.d = -T.a := by
  have e := (quarter_eqs h).2.1
  have hc := sense_ne_zero h
  have : T.a + T.d = 0 := by
    rcases mul_eq_zero.1 e with h0 | h0
    · exact absurd h0 hc
    · exact h0
  linarith

end Lin

open Lin

/-- **Commuting quarter turns of the plane are equal or opposite.** -/
theorem equal_or_opposite (T V : Lin) (hT : T.IsQuarter) (hU : V.IsQuarter)
    (hc : ∀ v, T.app (V.app v) = V.app (T.app v)) : V = T ∨ V = T.neg := by
  have hd := trace_zero hT
  have hh := trace_zero hU
  have hb := b_ne_zero hT
  have eT := (quarter_eqs hT).1
  have eU := (quarter_eqs hU).1
  have c1 := hc (1, 0); have c2 := hc (0, 1)
  simp only [app_mk, mul_one, mul_zero, add_zero, zero_add, Prod.mk.injEq] at c1 c2
  obtain ⟨c1a, c1b⟩ := c1; obtain ⟨c2a, c2b⟩ := c2
  rw [hd, hh] at c1b c2a
  -- c1a : T.a * V.a + T.b * V.c = V.a * T.a + V.b * T.c
  -- c2a : T.a * V.b + T.b * -V.a = V.a * T.b + V.b * -T.a
  have hbg : T.b * V.c = V.b * T.c := by linear_combination c1a
  have h2af : 2 * (T.a * V.b - T.b * V.a) = 0 := by linear_combination c2a
  have haf : T.a * V.b = T.b * V.a := by
    rcases mul_eq_zero.1 h2af with h | h
    · norm_num at h
    · linarith
  have hsq : (V.b - T.b) * (V.b + T.b) = 0 := by
    linear_combination V.b ^ 2 * eT - T.b ^ 2 * eU - (T.a * V.b + T.b * V.a) * haf
      + (T.b * V.b) * hbg
  rcases mul_eq_zero.1 hsq with h0 | h0
  · left
    have hf : V.b = T.b := by linarith
    have he : V.a = T.a := by
      apply mul_left_cancel₀ hb
      linear_combination -haf + T.a * hf
    have hg : V.c = T.c := by
      apply mul_left_cancel₀ hb
      linear_combination hbg + T.c * hf
    ext <;> simp_all
  · right
    have hf : V.b = -T.b := by linarith
    have he : V.a = -T.a := by
      apply mul_left_cancel₀ hb
      linear_combination -haf + T.a * hf
    have hg : V.c = -T.c := by
      apply mul_left_cancel₀ hb
      linear_combination hbg + T.c * hf
    ext <;> simp_all [Lin.neg]

namespace Joint

variable (J : Joint)

theorem T_quarter : J.T.IsQuarter := by
  intro v
  obtain ⟨x, rfl⟩ := J.onto v
  rw [← J.first, ← J.first, knock1_twice, map_neg]

theorem U_quarter : J.V.IsQuarter := by
  intro v
  obtain ⟨x, rfl⟩ := J.onto v
  rw [← J.second, ← J.second, knock2_twice, map_neg]

theorem commute : ∀ v, J.T.app (J.V.app v) = J.V.app (J.T.app v) := by
  intro v
  obtain ⟨x, rfl⟩ := J.onto v
  rw [← J.second, ← J.first, ← J.first, ← J.second, knocks_commute]

/-- The two knocks act on the joint by the same quarter turn, or by opposite ones. -/
theorem same_or_opposite : J.V = J.T ∨ J.V = J.T.neg :=
  equal_or_opposite J.T J.V J.T_quarter J.U_quarter J.commute

theorem two_v_zero (v : Plane) (h : v + v = 0) : v = 0 := by
  obtain ⟨v1, v2⟩ := v
  simp only [Prod.mk_add_mk, Prod.mk_eq_zero] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- If the joint cannot tell the knocks apart on a raw joint `z` where they are opposite, it reads
`z` as nought. -/
theorem kills (z : Raw) (hz : knock1 z = -knock2 z) (hsame : J.F (knock1 z) = J.F (knock2 z)) :
    J.F z = 0 := by
  have hneg : J.F (knock1 z) = -J.F (knock2 z) := by rw [hz, map_neg]
  have e : J.F (knock2 z) = -J.F (knock2 z) := hsame.symm.trans hneg
  have h2 : J.F (knock2 z) + J.F (knock2 z) = 0 := by
    nth_rewrite 1 [e]; exact neg_add_cancel _
  have h0 : J.F (knock1 z) = 0 := by rw [hsame]; exact two_v_zero _ h2
  rw [J.first] at h0
  have := J.T_quarter (J.F z)
  rw [h0, app_zero] at this
  exact neg_eq_zero.1 this.symm

end Joint

/-- **One sense picks the product.** If the two members' knocks turn the joint's plane in one
sense, the joint cannot tell which member turned, and it reads two raw joints alike whenever their
products agree. -/
theorem one_sense_is_the_product (J : Joint) (hsense : 0 < J.T.c * J.V.c) :
    (∀ x, J.F (knock1 x) = J.F (knock2 x)) ∧ (∀ x y, prodR x = prodR y → J.F x = J.F y) := by
  have hU : J.V = J.T := by
    rcases J.same_or_opposite with h | h
    · exact h
    · exfalso
      rw [h] at hsense
      simp only [Lin.neg] at hsense
      nlinarith [mul_self_nonneg J.T.c]
  have hsame : ∀ x, J.F (knock1 x) = J.F (knock2 x) := by
    intro x; rw [J.first, J.second, hU]
  refine ⟨hsame, fun x y hxy => ?_⟩
  have hz : prodR (x - y) = 0 := by rw [prodR_sub, hxy, sub_self]
  have h0 := J.kills (x - y) (opposite_where_prodR_zero _ hz) (hsame _)
  rw [map_sub, sub_eq_zero] at h0
  exact h0

/-- **Opposite senses pick the conjugate.** If the two knocks turn the plane in opposite senses,
the joint reads two raw joints alike whenever their conjugate readings agree. -/
theorem opposite_senses_is_the_conjugate (J : Joint) (hsense : J.T.c * J.V.c < 0) :
    (∀ x, J.F (knock2 x) = -J.F (knock1 x)) ∧ (∀ x y, conjR x = conjR y → J.F x = J.F y) := by
  have hU : J.V = J.T.neg := by
    rcases J.same_or_opposite with h | h
    · exfalso
      rw [h] at hsense
      nlinarith [mul_self_nonneg J.T.c]
    · exact h
  have hopp : ∀ x, J.F (knock2 x) = -J.F (knock1 x) := by
    intro x
    rw [J.first, J.second, hU]
    obtain ⟨v1, v2⟩ := J.F x
    simp only [Lin.neg, app_mk, Prod.neg_mk, Prod.mk.injEq]
    constructor <;> ring
  refine ⟨hopp, fun x y hxy => ?_⟩
  have hz : conjR (x - y) = 0 := by rw [conjR_sub, hxy, sub_self]
  set z := x - y with hzdef
  have heq : knock1 z = knock2 z := equal_where_conjR_zero z hz
  have e : J.F (knock1 z) = -J.F (knock1 z) := by
    have h := hopp z
    rw [← heq] at h
    exact h
  have h2 : J.F (knock1 z) + J.F (knock1 z) = 0 := by
    nth_rewrite 1 [e]; exact neg_add_cancel _
  have h0 : J.F (knock1 z) = 0 := Joint.two_v_zero _ h2
  rw [J.first] at h0
  have := J.T_quarter (J.F z)
  rw [h0, app_zero] at this
  have hz0 : J.F z = 0 := neg_eq_zero.1 this.symm
  rw [hzdef, map_sub, sub_eq_zero] at hz0
  exact hz0

theorem turnLin_app (v : Plane) : turnLin.app v = turn v := by
  obtain ⟨v1, v2⟩ := v; simp [turnLin, turn]

/-- The product reading turns with both knocks in one sense (lower-left entries `1` and `1`). -/
theorem product_reading_one_sense (x : Raw) :
    prodR (knock1 x) = turnLin.app (prodR x) ∧ prodR (knock2 x) = turnLin.app (prodR x) ∧
      0 < turnLin.c * turnLin.c := by
  refine ⟨?_, ?_, by decide⟩ <;> rw [turnLin_app]
  · exact (prodR_knocks x).1
  · exact (prodR_knocks x).2

/-- The conjugate reading turns with the two knocks in opposite senses (`1` and `-1`). -/
theorem conjugate_reading_opposite_senses (x : Raw) :
    conjR (knock1 x) = turnLin.app (conjR x) ∧ conjR (knock2 x) = turnLin.neg.app (conjR x) ∧
      turnLin.c * turnLin.neg.c < 0 := by
  refine ⟨?_, ?_, by decide⟩
  · rw [turnLin_app]; exact (conjR_knocks x).1
  · rw [(conjR_knocks x).2]
    obtain ⟨v1, v2⟩ := conjR x
    simp [turnLin, Lin.neg, turn]

end Builder.Orient572
