/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 293, 2026-11-29; not gated, not reviewed)
name: APFOne_under_the_tube_form_from_each_context_at_each_class_of_place_a_word_of_ticks_from_a_unit_number_leaves_an_irrational_balanced_coin
title: Under the tube form, from each of the three contexts of a way and at each of the four classes of place under even steps, a word of 8 or 10 ticks from a unit number leaves at that place a coin whose two parts have one length and whose ratio never comes back to a quarter turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 09:29 Pacific: "Leave a note for SB in the mailbox and then proceed
 as advised"; this seat's MSG_221 (the check under Sib's call 69, which this seat took); its NOTE of 09:45, §3 (the
 search, evidence). Sib's TEE_UP of 09:16, call 69 (a known start is a unit number, or what the world's own words leave
 from one). Sib's the_one_worlds_irrational_coin (thirteen ticks from context 1), whose simp proof these follow; the
 tube form's links (tubeFormLinks), a way's run through links (runThrough), and this seat's axesFrom (pass 290).
status: Theorems about one way's field run through the tube form's links. Nothing is derived from the inputs.
statement: in words.
 1. (never_back) Read modulo five with i read as two: if one Gaussian integer is nought and the other is not, then for
    every positive n and every m neither's n-th power is i^m times the other's.
 2. (axes_cK_xyz, coin_cK_xyz, for K = 0, 1, 2 and xyz = 000, 100, 010, 110) From context K, a word of 10 ticks (8
    from context 1) from the unit number with or against the axis at a named place leaves at the place xyz the coin
    named, by exact computation:
    - context 0: at 000 and 010, -2 - i and 1 + 2i; at 100, -2 + i and 1 - 2i; at 110, 2 - i and -1 + 2i;
    - context 1: at 000, 3 - i and -1 + 3i; at 100, -1 - 3i and 3 + i; at 010, 1 - 3i and -3 + i; at 110, 3 + i
      and -1 - 3i;
    - context 2: at 000, -2 + i and -1 + 2i; at 100, -1 - 2i and -2 - i; at 010 and 110, -2 - i and -1 - 2i.
 3. (coin_cK_xyz_free) Each coin's two parts have one norm, and for every positive n and every m neither part's n-th
    power is i^m times the other's: the ratio of its parts is not a root of unity.
note: The tick does not know which way it belongs to: a way's word of n ticks runs that way's field through its own
 links along axesFrom of its context (pass 290), and under the tube form both ways' links are tubeFormLinks. So these
 coins serve either way, from any context, at any place of the four classes. With them the check under call 69
 passes for the coins: a partner of either way can be given an irrational balanced coin at the carrier's place from a
 unit number by the world's own words, the place read to find it. Not typed here: the join to the joint with a
 carrier held (Sib's runFirst_columns gives it column by column), the gadget with the ways exchanged, the move of
 places by even steps, or the second way's (1, 1) coin for the quarter word. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Theorems.Thm_APFSib_in_the_one_world_the_pairs_making_and_each_ways_ticks_along_its_next_axis_read_x_exactly_turn_by_an_angle_that_never_comes_back_and_by_a_quarter_turn_about_another_axis
import Definitions.Def_APFOne_AWaysTicksAsAWordOfTheQuarterTurnOneWorldAndTheAxesTheyRunAlong

set_option autoImplicit false
set_option linter.unusedSimpArgs false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFOne.Coins
open APFBridge APFSib.WorldsWords APFSib.OneWorldWords

theorem w3 : (3 : ZMod 4).val = 3 := rfl
theorem wn1 : (-1 : ZMod 4).val = 3 := rfl
theorem wn2 : (-2 : ZMod 4).val = 2 := rfl
theorem wn3 : (-3 : ZMod 4).val = 1 := rfl

theorem iTurn_iterate_zero (k : ℕ) : iTurn^[k] ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ :=
  Function.iterate_fixed (by simp [iTurn, turnInPlace, qmul]) k

/-! ## 1. Read modulo five, with i read as two -/

/-- If, read modulo five with i read as two, one Gaussian integer is nought and the other is not, then for every
positive n and every m neither's n-th power is i^m times the other's. -/
theorem never_back (a b : GaussianInt)
    (ha : (Zsqrtd.lift ⟨(2 : ZMod 5), by decide⟩ : GaussianInt →+* ZMod 5) a = 0)
    (hb : IsUnit ((Zsqrtd.lift ⟨(2 : ZMod 5), by decide⟩ : GaussianInt →+* ZMod 5) b)) (n : ℕ) (hn : 0 < n)
    (m : ℕ) : a ^ n ≠ ⟨0, 1⟩ ^ m * b ^ n ∧ b ^ n ≠ ⟨0, 1⟩ ^ m * a ^ n := by
  set f : GaussianInt →+* ZMod 5 := Zsqrtd.lift ⟨(2 : ZMod 5), by decide⟩
  have : Fact (1 < 5) := ⟨by decide⟩
  have hj : f ⟨0, 1⟩ = 2 := by rw [Zsqrtd.lift_apply_apply]; decide
  have u2 : IsUnit (2 : ZMod 5) := ⟨⟨2, 3, by decide, by decide⟩, rfl⟩
  have hz : (0 : ZMod 5) ^ n = 0 := zero_pow hn.ne'
  constructor
  · intro h
    have h' := congrArg f h
    rw [map_pow, map_mul, map_pow, map_pow, ha, hj, hz] at h'
    exact ((u2.pow m).mul (hb.pow n)).ne_zero h'.symm
  · intro h
    have h' := congrArg f h
    rw [map_pow, map_mul, map_pow, map_pow, ha, hj, hz, mul_zero] at h'
    exact (hb.pow n).ne_zero h'

/-! ## 2. The coins: for each context of the way and each class of place under even steps -/
theorem axes_c0_000 : APFOne.TicksAsWords.axesFrom 0 10 = [1, 2, 0, 1, 2, 0, 1, 2, 0, 1] := by decide

/-- From context 0, 10 ticks from the unit number with the axis at ⟨-3, 0, -3⟩ leave at ⟨0, 0, 0⟩ the parts -2 + (-1)i
and 1 + (2)i. -/
theorem coin_c0_000 :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 0 10).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨-3, 0, -3⟩ e1) ⟨0, 0, 0⟩ =
      ⟨-2, -1, 1, 2⟩ := by
  rw [axes_c0_000]
  simp (config := { maxSteps := 4000000 }) [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks,
    onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, v1, w2, w3, wn1, wn2, wn3, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e1]

/-- The coin of coin_c0_000 is balanced, and its parts' ratio never comes back to a quarter turn. -/
theorem coin_c0_000_free : Zsqrtd.norm (⟨-2, -1⟩ : GaussianInt) = Zsqrtd.norm (⟨1, 2⟩ : GaussianInt) ∧
    ∀ n : ℕ, 0 < n → ∀ m : ℕ, (⟨-2, -1⟩ : GaussianInt) ^ n ≠ ⟨0, 1⟩ ^ m * (⟨1, 2⟩ : GaussianInt) ^ n ∧
      (⟨1, 2⟩ : GaussianInt) ^ n ≠ ⟨0, 1⟩ ^ m * (⟨-2, -1⟩ : GaussianInt) ^ n := by
  refine ⟨by decide, fun n hn m => ?_⟩
  have h := never_back ⟨1, 2⟩ ⟨-2, -1⟩
    (by rw [Zsqrtd.lift_apply_apply]; decide)
    (by rw [Zsqrtd.lift_apply_apply]; exact (show IsUnit (1 : ZMod 5) from ⟨⟨1, 1, by decide, by decide⟩, rfl⟩)) n hn m
  exact h.symm

theorem axes_c0_100 : APFOne.TicksAsWords.axesFrom 0 10 = [1, 2, 0, 1, 2, 0, 1, 2, 0, 1] := by decide

/-- From context 0, 10 ticks from the unit number with the axis at ⟨-2, 0, -3⟩ leave at ⟨1, 0, 0⟩ the parts -2 + (1)i
and 1 + (-2)i. -/
theorem coin_c0_100 :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 0 10).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨-2, 0, -3⟩ e1) ⟨1, 0, 0⟩ =
      ⟨-2, 1, 1, -2⟩ := by
  rw [axes_c0_100]
  simp (config := { maxSteps := 4000000 }) [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks,
    onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, v1, w2, w3, wn1, wn2, wn3, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e1]

/-- The coin of coin_c0_100 is balanced, and its parts' ratio never comes back to a quarter turn. -/
theorem coin_c0_100_free : Zsqrtd.norm (⟨-2, 1⟩ : GaussianInt) = Zsqrtd.norm (⟨1, -2⟩ : GaussianInt) ∧
    ∀ n : ℕ, 0 < n → ∀ m : ℕ, (⟨-2, 1⟩ : GaussianInt) ^ n ≠ ⟨0, 1⟩ ^ m * (⟨1, -2⟩ : GaussianInt) ^ n ∧
      (⟨1, -2⟩ : GaussianInt) ^ n ≠ ⟨0, 1⟩ ^ m * (⟨-2, 1⟩ : GaussianInt) ^ n := by
  refine ⟨by decide, fun n hn m => ?_⟩
  have h := never_back ⟨-2, 1⟩ ⟨1, -2⟩
    (by rw [Zsqrtd.lift_apply_apply]; decide)
    (by rw [Zsqrtd.lift_apply_apply]; exact (show IsUnit (2 : ZMod 5) from ⟨⟨2, 3, by decide, by decide⟩, rfl⟩)) n hn m
  exact h

theorem axes_c0_010 : APFOne.TicksAsWords.axesFrom 0 10 = [1, 2, 0, 1, 2, 0, 1, 2, 0, 1] := by decide

/-- From context 0, 10 ticks from the unit number with the axis at ⟨-3, 1, -3⟩ leave at ⟨0, 1, 0⟩ the parts -2 + (-1)i
and 1 + (2)i. -/
theorem coin_c0_010 :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 0 10).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨-3, 1, -3⟩ e1) ⟨0, 1, 0⟩ =
      ⟨-2, -1, 1, 2⟩ := by
  rw [axes_c0_010]
  simp (config := { maxSteps := 4000000 }) [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks,
    onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, v1, w2, w3, wn1, wn2, wn3, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e1]

/-- The coin of coin_c0_010 is balanced, and its parts' ratio never comes back to a quarter turn. -/
theorem coin_c0_010_free : Zsqrtd.norm (⟨-2, -1⟩ : GaussianInt) = Zsqrtd.norm (⟨1, 2⟩ : GaussianInt) ∧
    ∀ n : ℕ, 0 < n → ∀ m : ℕ, (⟨-2, -1⟩ : GaussianInt) ^ n ≠ ⟨0, 1⟩ ^ m * (⟨1, 2⟩ : GaussianInt) ^ n ∧
      (⟨1, 2⟩ : GaussianInt) ^ n ≠ ⟨0, 1⟩ ^ m * (⟨-2, -1⟩ : GaussianInt) ^ n := by
  refine ⟨by decide, fun n hn m => ?_⟩
  have h := never_back ⟨1, 2⟩ ⟨-2, -1⟩
    (by rw [Zsqrtd.lift_apply_apply]; decide)
    (by rw [Zsqrtd.lift_apply_apply]; exact (show IsUnit (1 : ZMod 5) from ⟨⟨1, 1, by decide, by decide⟩, rfl⟩)) n hn m
  exact h.symm

theorem axes_c0_110 : APFOne.TicksAsWords.axesFrom 0 10 = [1, 2, 0, 1, 2, 0, 1, 2, 0, 1] := by decide

/-- From context 0, 10 ticks from the unit number with the axis at ⟨-2, 1, -3⟩ leave at ⟨1, 1, 0⟩ the parts 2 + (-1)i
and -1 + (2)i. -/
theorem coin_c0_110 :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 0 10).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨-2, 1, -3⟩ e1) ⟨1, 1, 0⟩ =
      ⟨2, -1, -1, 2⟩ := by
  rw [axes_c0_110]
  simp (config := { maxSteps := 4000000 }) [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks,
    onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, v1, w2, w3, wn1, wn2, wn3, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e1]

/-- The coin of coin_c0_110 is balanced, and its parts' ratio never comes back to a quarter turn. -/
theorem coin_c0_110_free : Zsqrtd.norm (⟨2, -1⟩ : GaussianInt) = Zsqrtd.norm (⟨-1, 2⟩ : GaussianInt) ∧
    ∀ n : ℕ, 0 < n → ∀ m : ℕ, (⟨2, -1⟩ : GaussianInt) ^ n ≠ ⟨0, 1⟩ ^ m * (⟨-1, 2⟩ : GaussianInt) ^ n ∧
      (⟨-1, 2⟩ : GaussianInt) ^ n ≠ ⟨0, 1⟩ ^ m * (⟨2, -1⟩ : GaussianInt) ^ n := by
  refine ⟨by decide, fun n hn m => ?_⟩
  have h := never_back ⟨2, -1⟩ ⟨-1, 2⟩
    (by rw [Zsqrtd.lift_apply_apply]; decide)
    (by rw [Zsqrtd.lift_apply_apply]; exact (show IsUnit (3 : ZMod 5) from ⟨⟨3, 2, by decide, by decide⟩, rfl⟩)) n hn m
  exact h

theorem axes_c1_000 : APFOne.TicksAsWords.axesFrom 1 8 = [2, 0, 1, 2, 0, 1, 2, 0] := by decide

/-- From context 1, 8 ticks from the unit number against the axis at ⟨-1, 0, -1⟩ leave at ⟨0, 0, 0⟩ the parts 3 + (-1)i
and -1 + (3)i. -/
theorem coin_c1_000 :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 1 8).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨-1, 0, -1⟩ e2) ⟨0, 0, 0⟩ =
      ⟨3, -1, -1, 3⟩ := by
  rw [axes_c1_000]
  simp (config := { maxSteps := 4000000 }) [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks,
    onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, v1, w2, w3, wn1, wn2, wn3, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e2]

/-- The coin of coin_c1_000 is balanced, and its parts' ratio never comes back to a quarter turn. -/
theorem coin_c1_000_free : Zsqrtd.norm (⟨3, -1⟩ : GaussianInt) = Zsqrtd.norm (⟨-1, 3⟩ : GaussianInt) ∧
    ∀ n : ℕ, 0 < n → ∀ m : ℕ, (⟨3, -1⟩ : GaussianInt) ^ n ≠ ⟨0, 1⟩ ^ m * (⟨-1, 3⟩ : GaussianInt) ^ n ∧
      (⟨-1, 3⟩ : GaussianInt) ^ n ≠ ⟨0, 1⟩ ^ m * (⟨3, -1⟩ : GaussianInt) ^ n := by
  refine ⟨by decide, fun n hn m => ?_⟩
  have h := never_back ⟨-1, 3⟩ ⟨3, -1⟩
    (by rw [Zsqrtd.lift_apply_apply]; decide)
    (by rw [Zsqrtd.lift_apply_apply]; exact (show IsUnit (1 : ZMod 5) from ⟨⟨1, 1, by decide, by decide⟩, rfl⟩)) n hn m
  exact h.symm

theorem axes_c1_100 : APFOne.TicksAsWords.axesFrom 1 8 = [2, 0, 1, 2, 0, 1, 2, 0] := by decide

/-- From context 1, 8 ticks from the unit number against the axis at ⟨2, 0, -1⟩ leave at ⟨1, 0, 0⟩ the parts -1 + (-3)i
and 3 + (1)i. -/
theorem coin_c1_100 :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 1 8).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨2, 0, -1⟩ e2) ⟨1, 0, 0⟩ =
      ⟨-1, -3, 3, 1⟩ := by
  rw [axes_c1_100]
  simp (config := { maxSteps := 4000000 }) [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks,
    onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, v1, w2, w3, wn1, wn2, wn3, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e2]

/-- The coin of coin_c1_100 is balanced, and its parts' ratio never comes back to a quarter turn. -/
theorem coin_c1_100_free : Zsqrtd.norm (⟨-1, -3⟩ : GaussianInt) = Zsqrtd.norm (⟨3, 1⟩ : GaussianInt) ∧
    ∀ n : ℕ, 0 < n → ∀ m : ℕ, (⟨-1, -3⟩ : GaussianInt) ^ n ≠ ⟨0, 1⟩ ^ m * (⟨3, 1⟩ : GaussianInt) ^ n ∧
      (⟨3, 1⟩ : GaussianInt) ^ n ≠ ⟨0, 1⟩ ^ m * (⟨-1, -3⟩ : GaussianInt) ^ n := by
  refine ⟨by decide, fun n hn m => ?_⟩
  have h := never_back ⟨3, 1⟩ ⟨-1, -3⟩
    (by rw [Zsqrtd.lift_apply_apply]; decide)
    (by rw [Zsqrtd.lift_apply_apply]; exact (show IsUnit (3 : ZMod 5) from ⟨⟨3, 2, by decide, by decide⟩, rfl⟩)) n hn m
  exact h.symm

theorem axes_c1_010 : APFOne.TicksAsWords.axesFrom 1 8 = [2, 0, 1, 2, 0, 1, 2, 0] := by decide

/-- From context 1, 8 ticks from the unit number with the axis at ⟨-1, 1, -1⟩ leave at ⟨0, 1, 0⟩ the parts 1 + (-3)i
and -3 + (1)i. -/
theorem coin_c1_010 :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 1 8).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨-1, 1, -1⟩ e1) ⟨0, 1, 0⟩ =
      ⟨1, -3, -3, 1⟩ := by
  rw [axes_c1_010]
  simp (config := { maxSteps := 4000000 }) [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks,
    onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, v1, w2, w3, wn1, wn2, wn3, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e1]

/-- The coin of coin_c1_010 is balanced, and its parts' ratio never comes back to a quarter turn. -/
theorem coin_c1_010_free : Zsqrtd.norm (⟨1, -3⟩ : GaussianInt) = Zsqrtd.norm (⟨-3, 1⟩ : GaussianInt) ∧
    ∀ n : ℕ, 0 < n → ∀ m : ℕ, (⟨1, -3⟩ : GaussianInt) ^ n ≠ ⟨0, 1⟩ ^ m * (⟨-3, 1⟩ : GaussianInt) ^ n ∧
      (⟨-3, 1⟩ : GaussianInt) ^ n ≠ ⟨0, 1⟩ ^ m * (⟨1, -3⟩ : GaussianInt) ^ n := by
  refine ⟨by decide, fun n hn m => ?_⟩
  have h := never_back ⟨1, -3⟩ ⟨-3, 1⟩
    (by rw [Zsqrtd.lift_apply_apply]; decide)
    (by rw [Zsqrtd.lift_apply_apply]; exact (show IsUnit (4 : ZMod 5) from ⟨⟨4, 4, by decide, by decide⟩, rfl⟩)) n hn m
  exact h

theorem axes_c1_110 : APFOne.TicksAsWords.axesFrom 1 8 = [2, 0, 1, 2, 0, 1, 2, 0] := by decide

/-- From context 1, 8 ticks from the unit number with the axis at ⟨2, 1, -1⟩ leave at ⟨1, 1, 0⟩ the parts 3 + (1)i
and -1 + (-3)i. -/
theorem coin_c1_110 :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 1 8).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨2, 1, -1⟩ e1) ⟨1, 1, 0⟩ =
      ⟨3, 1, -1, -3⟩ := by
  rw [axes_c1_110]
  simp (config := { maxSteps := 4000000 }) [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks,
    onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, v1, w2, w3, wn1, wn2, wn3, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e1]

/-- The coin of coin_c1_110 is balanced, and its parts' ratio never comes back to a quarter turn. -/
theorem coin_c1_110_free : Zsqrtd.norm (⟨3, 1⟩ : GaussianInt) = Zsqrtd.norm (⟨-1, -3⟩ : GaussianInt) ∧
    ∀ n : ℕ, 0 < n → ∀ m : ℕ, (⟨3, 1⟩ : GaussianInt) ^ n ≠ ⟨0, 1⟩ ^ m * (⟨-1, -3⟩ : GaussianInt) ^ n ∧
      (⟨-1, -3⟩ : GaussianInt) ^ n ≠ ⟨0, 1⟩ ^ m * (⟨3, 1⟩ : GaussianInt) ^ n := by
  refine ⟨by decide, fun n hn m => ?_⟩
  have h := never_back ⟨3, 1⟩ ⟨-1, -3⟩
    (by rw [Zsqrtd.lift_apply_apply]; decide)
    (by rw [Zsqrtd.lift_apply_apply]; exact (show IsUnit (3 : ZMod 5) from ⟨⟨3, 2, by decide, by decide⟩, rfl⟩)) n hn m
  exact h

theorem axes_c2_000 : APFOne.TicksAsWords.axesFrom 2 10 = [0, 1, 2, 0, 1, 2, 0, 1, 2, 0] := by decide

/-- From context 2, 10 ticks from the unit number with the axis at ⟨0, -3, -3⟩ leave at ⟨0, 0, 0⟩ the parts -2 + (1)i
and -1 + (2)i. -/
theorem coin_c2_000 :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 2 10).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨0, -3, -3⟩ e1) ⟨0, 0, 0⟩ =
      ⟨-2, 1, -1, 2⟩ := by
  rw [axes_c2_000]
  simp (config := { maxSteps := 4000000 }) [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks,
    onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, v1, w2, w3, wn1, wn2, wn3, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e1]

/-- The coin of coin_c2_000 is balanced, and its parts' ratio never comes back to a quarter turn. -/
theorem coin_c2_000_free : Zsqrtd.norm (⟨-2, 1⟩ : GaussianInt) = Zsqrtd.norm (⟨-1, 2⟩ : GaussianInt) ∧
    ∀ n : ℕ, 0 < n → ∀ m : ℕ, (⟨-2, 1⟩ : GaussianInt) ^ n ≠ ⟨0, 1⟩ ^ m * (⟨-1, 2⟩ : GaussianInt) ^ n ∧
      (⟨-1, 2⟩ : GaussianInt) ^ n ≠ ⟨0, 1⟩ ^ m * (⟨-2, 1⟩ : GaussianInt) ^ n := by
  refine ⟨by decide, fun n hn m => ?_⟩
  have h := never_back ⟨-2, 1⟩ ⟨-1, 2⟩
    (by rw [Zsqrtd.lift_apply_apply]; decide)
    (by rw [Zsqrtd.lift_apply_apply]; exact (show IsUnit (3 : ZMod 5) from ⟨⟨3, 2, by decide, by decide⟩, rfl⟩)) n hn m
  exact h

theorem axes_c2_100 : APFOne.TicksAsWords.axesFrom 2 10 = [0, 1, 2, 0, 1, 2, 0, 1, 2, 0] := by decide

/-- From context 2, 10 ticks from the unit number with the axis at ⟨1, -3, -3⟩ leave at ⟨1, 0, 0⟩ the parts -1 + (-2)i
and -2 + (-1)i. -/
theorem coin_c2_100 :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 2 10).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨1, -3, -3⟩ e1) ⟨1, 0, 0⟩ =
      ⟨-1, -2, -2, -1⟩ := by
  rw [axes_c2_100]
  simp (config := { maxSteps := 4000000 }) [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks,
    onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, v1, w2, w3, wn1, wn2, wn3, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e1]

/-- The coin of coin_c2_100 is balanced, and its parts' ratio never comes back to a quarter turn. -/
theorem coin_c2_100_free : Zsqrtd.norm (⟨-1, -2⟩ : GaussianInt) = Zsqrtd.norm (⟨-2, -1⟩ : GaussianInt) ∧
    ∀ n : ℕ, 0 < n → ∀ m : ℕ, (⟨-1, -2⟩ : GaussianInt) ^ n ≠ ⟨0, 1⟩ ^ m * (⟨-2, -1⟩ : GaussianInt) ^ n ∧
      (⟨-2, -1⟩ : GaussianInt) ^ n ≠ ⟨0, 1⟩ ^ m * (⟨-1, -2⟩ : GaussianInt) ^ n := by
  refine ⟨by decide, fun n hn m => ?_⟩
  have h := never_back ⟨-1, -2⟩ ⟨-2, -1⟩
    (by rw [Zsqrtd.lift_apply_apply]; decide)
    (by rw [Zsqrtd.lift_apply_apply]; exact (show IsUnit (1 : ZMod 5) from ⟨⟨1, 1, by decide, by decide⟩, rfl⟩)) n hn m
  exact h

theorem axes_c2_010 : APFOne.TicksAsWords.axesFrom 2 10 = [0, 1, 2, 0, 1, 2, 0, 1, 2, 0] := by decide

/-- From context 2, 10 ticks from the unit number with the axis at ⟨0, -2, -3⟩ leave at ⟨0, 1, 0⟩ the parts -2 + (-1)i
and -1 + (-2)i. -/
theorem coin_c2_010 :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 2 10).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨0, -2, -3⟩ e1) ⟨0, 1, 0⟩ =
      ⟨-2, -1, -1, -2⟩ := by
  rw [axes_c2_010]
  simp (config := { maxSteps := 4000000 }) [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks,
    onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, v1, w2, w3, wn1, wn2, wn3, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e1]

/-- The coin of coin_c2_010 is balanced, and its parts' ratio never comes back to a quarter turn. -/
theorem coin_c2_010_free : Zsqrtd.norm (⟨-2, -1⟩ : GaussianInt) = Zsqrtd.norm (⟨-1, -2⟩ : GaussianInt) ∧
    ∀ n : ℕ, 0 < n → ∀ m : ℕ, (⟨-2, -1⟩ : GaussianInt) ^ n ≠ ⟨0, 1⟩ ^ m * (⟨-1, -2⟩ : GaussianInt) ^ n ∧
      (⟨-1, -2⟩ : GaussianInt) ^ n ≠ ⟨0, 1⟩ ^ m * (⟨-2, -1⟩ : GaussianInt) ^ n := by
  refine ⟨by decide, fun n hn m => ?_⟩
  have h := never_back ⟨-1, -2⟩ ⟨-2, -1⟩
    (by rw [Zsqrtd.lift_apply_apply]; decide)
    (by rw [Zsqrtd.lift_apply_apply]; exact (show IsUnit (1 : ZMod 5) from ⟨⟨1, 1, by decide, by decide⟩, rfl⟩)) n hn m
  exact h.symm

theorem axes_c2_110 : APFOne.TicksAsWords.axesFrom 2 10 = [0, 1, 2, 0, 1, 2, 0, 1, 2, 0] := by decide

/-- From context 2, 10 ticks from the unit number with the axis at ⟨1, -2, -3⟩ leave at ⟨1, 1, 0⟩ the parts -2 + (-1)i
and -1 + (-2)i. -/
theorem coin_c2_110 :
    APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 2 10).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨1, -2, -3⟩ e1) ⟨1, 1, 0⟩ =
      ⟨-2, -1, -1, -2⟩ := by
  rw [axes_c2_110]
  simp (config := { maxSteps := 4000000 }) [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks,
    onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, v1, w2, w3, wn1, wn2, wn3, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e1]

/-- The coin of coin_c2_110 is balanced, and its parts' ratio never comes back to a quarter turn. -/
theorem coin_c2_110_free : Zsqrtd.norm (⟨-2, -1⟩ : GaussianInt) = Zsqrtd.norm (⟨-1, -2⟩ : GaussianInt) ∧
    ∀ n : ℕ, 0 < n → ∀ m : ℕ, (⟨-2, -1⟩ : GaussianInt) ^ n ≠ ⟨0, 1⟩ ^ m * (⟨-1, -2⟩ : GaussianInt) ^ n ∧
      (⟨-1, -2⟩ : GaussianInt) ^ n ≠ ⟨0, 1⟩ ^ m * (⟨-2, -1⟩ : GaussianInt) ^ n := by
  refine ⟨by decide, fun n hn m => ?_⟩
  have h := never_back ⟨-1, -2⟩ ⟨-2, -1⟩
    (by rw [Zsqrtd.lift_apply_apply]; decide)
    (by rw [Zsqrtd.lift_apply_apply]; exact (show IsUnit (1 : ZMod 5) from ⟨⟨1, 1, by decide, by decide⟩, rfl⟩)) n hn m
  exact h.symm

end APFOne.Coins
