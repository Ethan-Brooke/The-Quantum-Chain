/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed, not filed in the tree)
name: APFSib_at_every_situation_the_one_worlds_weak_gadget_with_the_partner_held_raw_in_a_coin_of_weights_one_to_two_sums_to_one_and_reads_the_carriers_sides_a_third_to_two_thirds
title: At every situation, whichever way carries, the one world's weak gadget, the partner held raw in a coin whose two
 parts weigh one to two, sums to one, has the clean gadget's sandwich on every branch, and reads the carrier's two
 sides a third to two thirds, taking neither side
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 15:02 Pacific: "You're on the right track with your hint follow that
 thread. Keep pulling it. It's about the raw states of the occupant." The Def drawn with this file. This seat's
 assembly (row 154: coin_moved, cpart_turn, normSq_scale, gadgetRawSecond_eq, fin3_cases) and raw instruments (row
 153: gadgetRaw_K, gadget_K0, gadget_K1, gadget_complete, gadget_shape). The builder's coin file (row 141), for the
 simp lemmas v1 and iTurn_iterate_zero.
status: PROVED, from the Def and the files named.
statement: in words.
 1. (wclass_cC_XY) From each context, at each of the four class places, the word of the Def leaves the number named,
    its parts of weights one and two: four and two, or two and four.
 2. (weakCoin_fit) At every place and from every context, the weak coin has both parts not nought, one part's weight
    twice the other's; a turn by a power of i keeps this.
 3. (worldWeak_eq, worldWeak_complete) At every situation, whichever way carries, the world's weak gadget is the
    clean gadget's raw instrument with the weak coin, and its operators' squares sum to one.
 4. (worldWeak_shape) Each branch sandwiches every F as a weight times D(t)ᴴ F D(t), where t is i times the coin's
    second part over its first, or its first over i times its second, so that |t|² is two or a half: not a turn.
 5. (worldWeak_reads) The first two branches together give the carrier's two sides the weights of the coin's two
    parts, a third and two thirds either way round; the other two give the complement. Neither side is taken.
note: With the balanced coins of the clean gadget the weights are a half each and the gadget learns nothing; with this
 coin the partner, held raw, gives a reading that leaves the carrier in superposition. That this lets the fragment
 meet the measurement part of the closure reading is not claimed here. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses,
 is discharged.
-/
import Definitions.Def_APFSib_TheOneWorldsWeakGadgetAtEverySituationThePartnerHeldRawInAnUnbalancedCoinFromTheWorldsOwnWordsWithWeightsOneToTwo
import Theorems.Thm_APFSib_at_every_situation_either_way_carrying_the_one_worlds_clean_gadget_and_x_reading_have_the_turns_and_readings_shapes_and_with_a_quarter_instrument_give_the_effect_and_state_parts

set_option autoImplicit false

open Matrix APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFSib.Steering APFSib.WorldInst APFSib.WorldJoin

namespace APFSib.WeakGadget
open APFBridge APFSib.WorldsWords APFSib.OneWorldWords APFOne.Coins

/-! ## 1. The weak coins at the class places -/

theorem wax_0 : APFOne.TicksAsWords.axesFrom 0 6 = [1, 2, 0, 1, 2, 0] := by decide

theorem wax_1 : APFOne.TicksAsWords.axesFrom 1 7 = [2, 0, 1, 2, 0, 1, 2] := by decide

theorem wax_2 : APFOne.TicksAsWords.axesFrom 2 5 = [0, 1, 2, 0, 1] := by decide

/-- From context 0, 6 ticks from e2 at ⟨0, 0, -2⟩ leave at ⟨0, 0, 0⟩ the parts 0 + (2)i and 1 + (1)i. -/
theorem wclass_c0_00 : wClass 0 0 0 = ⟨0, 2, 1, 1⟩ := by
  show APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 0 6).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨0, 0, -2⟩ e2) ⟨0, 0, 0⟩ = _
  rw [wax_0]
  simp (config := { maxSteps := 4000000 }) [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, v1, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e2]

/-- From context 0, 6 ticks from e2 at ⟨0, 1, -2⟩ leave at ⟨0, 1, 0⟩ the parts 0 + (2)i and -1 + (1)i. -/
theorem wclass_c0_01 : wClass 0 0 1 = ⟨0, 2, -1, 1⟩ := by
  show APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 0 6).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨0, 1, -2⟩ e2) ⟨0, 1, 0⟩ = _
  rw [wax_0]
  simp (config := { maxSteps := 4000000 }) [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, v1, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e2]

/-- From context 0, 6 ticks from e1 at ⟨1, 0, -2⟩ leave at ⟨1, 0, 0⟩ the parts -1 + (1)i and 0 + (2)i. -/
theorem wclass_c0_10 : wClass 0 1 0 = ⟨-1, 1, 0, 2⟩ := by
  show APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 0 6).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨1, 0, -2⟩ e1) ⟨1, 0, 0⟩ = _
  rw [wax_0]
  simp (config := { maxSteps := 4000000 }) [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, v1, w2, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e1]

/-- From context 0, 6 ticks from e1 at ⟨1, 1, -2⟩ leave at ⟨1, 1, 0⟩ the parts 1 + (1)i and 0 + (2)i. -/
theorem wclass_c0_11 : wClass 0 1 1 = ⟨1, 1, 0, 2⟩ := by
  show APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 0 6).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨1, 1, -2⟩ e1) ⟨1, 1, 0⟩ = _
  rw [wax_0]
  simp (config := { maxSteps := 4000000 }) [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, v1, wn2, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e1]

/-- From context 1, 7 ticks from e1 at ⟨2, 0, -1⟩ leave at ⟨0, 0, 0⟩ the parts 0 + (2)i and 1 + (1)i. -/
theorem wclass_c1_00 : wClass 1 0 0 = ⟨0, 2, 1, 1⟩ := by
  show APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 1 7).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨2, 0, -1⟩ e1) ⟨0, 0, 0⟩ = _
  rw [wax_1]
  simp (config := { maxSteps := 4000000 }) [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, v1, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e1]

/-- From context 1, 7 ticks from e1 at ⟨2, 1, -1⟩ leave at ⟨0, 1, 0⟩ the parts 2 + (0)i and 1 + (-1)i. -/
theorem wclass_c1_01 : wClass 1 0 1 = ⟨2, 0, 1, -1⟩ := by
  show APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 1 7).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨2, 1, -1⟩ e1) ⟨0, 1, 0⟩ = _
  rw [wax_1]
  simp (config := { maxSteps := 4000000 }) [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e1]

/-- From context 1, 7 ticks from e1 at ⟨-1, 0, -1⟩ leave at ⟨1, 0, 0⟩ the parts 0 + (2)i and -1 + (1)i. -/
theorem wclass_c1_10 : wClass 1 1 0 = ⟨0, 2, -1, 1⟩ := by
  show APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 1 7).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨-1, 0, -1⟩ e1) ⟨1, 0, 0⟩ = _
  rw [wax_1]
  simp (config := { maxSteps := 4000000 }) [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, v1, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e1]

/-- From context 1, 7 ticks from e1 at ⟨-1, 1, -1⟩ leave at ⟨1, 1, 0⟩ the parts -2 + (0)i and -1 + (-1)i. -/
theorem wclass_c1_11 : wClass 1 1 1 = ⟨-2, 0, -1, -1⟩ := by
  show APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 1 7).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨-1, 1, -1⟩ e1) ⟨1, 1, 0⟩ = _
  rw [wax_1]
  simp (config := { maxSteps := 4000000 }) [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, v1, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e1]

/-- From context 2, 5 ticks from e2 at ⟨0, 0, -1⟩ leave at ⟨0, 0, 0⟩ the parts 0 + (-2)i and 1 + (1)i. -/
theorem wclass_c2_00 : wClass 2 0 0 = ⟨0, -2, 1, 1⟩ := by
  show APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 2 5).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨0, 0, -1⟩ e2) ⟨0, 0, 0⟩ = _
  rw [wax_2]
  simp (config := { maxSteps := 4000000 }) [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, v1, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e2]

/-- From context 2, 5 ticks from e2 at ⟨0, 1, -1⟩ leave at ⟨0, 1, 0⟩ the parts -1 + (-1)i and 2 + (0)i. -/
theorem wclass_c2_01 : wClass 2 0 1 = ⟨-1, -1, 2, 0⟩ := by
  show APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 2 5).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨0, 1, -1⟩ e2) ⟨0, 1, 0⟩ = _
  rw [wax_2]
  simp (config := { maxSteps := 4000000 }) [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e2]

/-- From context 2, 5 ticks from e2 at ⟨1, 0, -1⟩ leave at ⟨1, 0, 0⟩ the parts 0 + (-2)i and 1 + (-1)i. -/
theorem wclass_c2_10 : wClass 2 1 0 = ⟨0, -2, 1, -1⟩ := by
  show APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 2 5).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨1, 0, -1⟩ e2) ⟨1, 0, 0⟩ = _
  rw [wax_2]
  simp (config := { maxSteps := 4000000 }) [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, v1, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e2]

/-- From context 2, 5 ticks from e2 at ⟨1, 1, -1⟩ leave at ⟨1, 1, 0⟩ the parts 1 + (-1)i and 2 + (0)i. -/
theorem wclass_c2_11 : wClass 2 1 1 = ⟨1, -1, 2, 0⟩ := by
  show APFOne.Mirror.runThrough APFOne.TubeForm.tubeFormLinks
      ((APFOne.TicksAsWords.axesFrom 2 5).map APFOne.Mirror.OneStep.tick) (onlyAt ⟨1, 1, -1⟩ e2) ⟨1, 1, 0⟩ = _
  rw [wax_2]
  simp (config := { maxSteps := 4000000 }) [APFOne.Mirror.runThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, v1, iTurn_iterate_zero, iTurn, turnInPlace, qmul, e2]

/-! ## 2. What the weak coins carry, at every place -/

/-- A coin of integers with both parts not nought and weights one to two, either way round. -/
theorem value_fitW (a b c d : ℤ) (hA : 0 < a ^ 2 + b ^ 2) (hB : 0 < c ^ 2 + d ^ 2)
    (h : a ^ 2 + b ^ 2 = 2 * (c ^ 2 + d ^ 2) ∨ 2 * (a ^ 2 + b ^ 2) = c ^ 2 + d ^ 2) :
    cpart true (⟨a, b, c, d⟩ : Num4) ≠ 0 ∧ cpart false (⟨a, b, c, d⟩ : Num4) ≠ 0 ∧
      (Complex.normSq (cpart true (⟨a, b, c, d⟩ : Num4)) = 2 * Complex.normSq (cpart false (⟨a, b, c, d⟩ : Num4)) ∨
        2 * Complex.normSq (cpart true (⟨a, b, c, d⟩ : Num4)) = Complex.normSq (cpart false (⟨a, b, c, d⟩ : Num4))) := by
  have eA : Complex.normSq (cpart true (⟨a, b, c, d⟩ : Num4)) = ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by
    simp only [cpart, Complex.normSq_apply]; push_cast; ring
  have eB : Complex.normSq (cpart false (⟨a, b, c, d⟩ : Num4)) = ((c ^ 2 + d ^ 2 : ℤ) : ℝ) := by
    simp only [cpart, Complex.normSq_apply]; push_cast; ring
  have hA' : (0 : ℝ) < ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by exact_mod_cast hA
  have hB' : (0 : ℝ) < ((c ^ 2 + d ^ 2 : ℤ) : ℝ) := by exact_mod_cast hB
  refine ⟨?_, ?_, ?_⟩
  · intro h0; rw [← Complex.normSq_eq_zero, eA] at h0; linarith
  · intro h0; rw [← Complex.normSq_eq_zero, eB] at h0; linarith
  · rw [eA, eB]
    rcases h with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h

/-- The weak coin at every class place. -/
theorem wClass_fit (c : Fin 3) (x y : ℤ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    cpart true (wClass c x y) ≠ 0 ∧ cpart false (wClass c x y) ≠ 0 ∧
      (Complex.normSq (cpart true (wClass c x y)) = 2 * Complex.normSq (cpart false (wClass c x y)) ∨
        2 * Complex.normSq (cpart true (wClass c x y)) = Complex.normSq (cpart false (wClass c x y))) := by
  rcases fin3_cases c with rfl | rfl | rfl <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rw [wclass_c0_00]; exact value_fitW _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · rw [wclass_c0_01]; exact value_fitW _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · rw [wclass_c0_10]; exact value_fitW _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · rw [wclass_c0_11]; exact value_fitW _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · rw [wclass_c1_00]; exact value_fitW _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · rw [wclass_c1_01]; exact value_fitW _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · rw [wclass_c1_10]; exact value_fitW _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · rw [wclass_c1_11]; exact value_fitW _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · rw [wclass_c2_00]; exact value_fitW _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · rw [wclass_c2_01]; exact value_fitW _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · rw [wclass_c2_10]; exact value_fitW _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · rw [wclass_c2_11]; exact value_fitW _ _ _ _ (by norm_num) (by norm_num) (by norm_num)

theorem weakCoin_turned (c : Fin 3) (p : V3) : ∃ n : ZMod 4, weakCoin c p = iPow n (wClass c (p.x % 2) (p.y % 2)) :=
  coin_moved _ _ _ p

/-- At every place and from every context, the weak coin has parts not nought, with weights one to two. -/
theorem weakCoin_fit (c : Fin 3) (p : V3) :
    cpart true (weakCoin c p) ≠ 0 ∧ cpart false (weakCoin c p) ≠ 0 ∧
      (Complex.normSq (cpart true (weakCoin c p)) = 2 * Complex.normSq (cpart false (weakCoin c p)) ∨
        2 * Complex.normSq (cpart true (weakCoin c p)) = Complex.normSq (cpart false (weakCoin c p))) := by
  obtain ⟨n, hn⟩ := weakCoin_turned c p
  obtain ⟨hA, hB, hr⟩ := wClass_fit c (p.x % 2) (p.y % 2) (Int.emod_two_eq_zero_or_one _)
    (Int.emod_two_eq_zero_or_one _)
  have hI : Complex.I ^ n.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  rw [hn, cpart_turn, cpart_turn, Complex.normSq_mul, Complex.normSq_mul, APFSib.WorldInst.normSq_I_pow, one_mul,
    one_mul]
  exact ⟨mul_ne_zero hI hA, mul_ne_zero hI hB, hr⟩

/-! ## 3. The weak gadget at every situation -/

theorem wTotal_pos (s : Sit) : 0 < wTotal s := by
  have h := Complex.normSq_pos.mpr (weakCoin_fit s.2.1 s.2.2).1
  have h2 := Complex.normSq_nonneg (cpart false (weakCoin s.2.1 s.2.2))
  unfold wTotal
  linarith

/-- At every situation, whichever way carries, the world's weak gadget is the raw clean gadget with the weak coin. -/
theorem worldWeak_eq (s : Sit) :
    worldWeak s = gadgetRaw (wAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (wAxis s.2.1)) s.2.2
      (weakCoin s.2.1 s.2.2) (scale (wTotal s)) s := by
  unfold worldWeak
  split_ifs
  · rfl
  · exact gadgetRawSecond_eq _ _ _ _ _ _

/-- At every situation, the weak gadget's operators' squares sum to one. -/
theorem worldWeak_complete (s : Sit) : ∑ j, ((worldWeak s).K j)ᴴ * (worldWeak s).K j = 1 := by
  rw [worldWeak_eq]
  exact gadget_complete _ _ _ _ _ _ (normSq_scale _ (wTotal_pos s))

/-- At every situation, each branch of the weak gadget sandwiches every F as a weight times D(t)ᴴ F D(t), and the
ends where it ends are s. -/
theorem worldWeak_shape (s : Sit) (F : M2) (j : Fin 4) :
    ((gadgetRaw (wAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (wAxis s.2.1)) s.2.2 (weakCoin s.2.1 s.2.2)
        (scale (wTotal s)) s).K j)ᴴ * F *
      (gadgetRaw (wAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (wAxis s.2.1)) s.2.2 (weakCoin s.2.1 s.2.2)
        (scale (wTotal s)) s).K j =
      ((Complex.normSq (scale (wTotal s)) * Complex.normSq (![cpart true (weakCoin s.2.1 s.2.2),
          cpart true (weakCoin s.2.1 s.2.2), Complex.I * cpart false (weakCoin s.2.1 s.2.2),
          -(Complex.I * cpart false (weakCoin s.2.1 s.2.2))] j) : ℝ) : ℂ) •
        ((D (![Complex.I * cpart false (weakCoin s.2.1 s.2.2) / cpart true (weakCoin s.2.1 s.2.2),
            -(Complex.I * cpart false (weakCoin s.2.1 s.2.2)) / cpart true (weakCoin s.2.1 s.2.2),
            cpart true (weakCoin s.2.1 s.2.2) / (Complex.I * cpart false (weakCoin s.2.1 s.2.2)),
            cpart true (weakCoin s.2.1 s.2.2) / -(Complex.I * cpart false (weakCoin s.2.1 s.2.2))] j))ᴴ * F *
          D (![Complex.I * cpart false (weakCoin s.2.1 s.2.2) / cpart true (weakCoin s.2.1 s.2.2),
            -(Complex.I * cpart false (weakCoin s.2.1 s.2.2)) / cpart true (weakCoin s.2.1 s.2.2),
            cpart true (weakCoin s.2.1 s.2.2) / (Complex.I * cpart false (weakCoin s.2.1 s.2.2)),
            cpart true (weakCoin s.2.1 s.2.2) / -(Complex.I * cpart false (weakCoin s.2.1 s.2.2))] j)) :=
  gadget_shape _ _ _ _ _ _ (weakCoin_fit s.2.1 s.2.2).1 (weakCoin_fit s.2.1 s.2.2).2.1 F j

theorem diag_ct_mul_self (A B : ℂ) :
    (!![A, 0; 0, B])ᴴ * !![A, 0; 0, B] =
      !![((Complex.normSq A : ℝ) : ℂ), 0; 0, ((Complex.normSq B : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_eq_conj_mul_self]

/-- At every situation, the weak gadget's first two branches read the carrier's two sides with the weights of the
coin's two parts, a third and two thirds either way round: a reading that takes neither side. -/
theorem worldWeak_reads (s : Sit) :
    ((gadgetRaw (wAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (wAxis s.2.1)) s.2.2 (weakCoin s.2.1 s.2.2)
        (scale (wTotal s)) s).K (0 : Fin 4))ᴴ *
      (gadgetRaw (wAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (wAxis s.2.1)) s.2.2 (weakCoin s.2.1 s.2.2)
        (scale (wTotal s)) s).K (0 : Fin 4) +
    ((gadgetRaw (wAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (wAxis s.2.1)) s.2.2 (weakCoin s.2.1 s.2.2)
        (scale (wTotal s)) s).K (1 : Fin 4))ᴴ *
      (gadgetRaw (wAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (wAxis s.2.1)) s.2.2 (weakCoin s.2.1 s.2.2)
        (scale (wTotal s)) s).K (1 : Fin 4) =
      !![((Complex.normSq (cpart true (weakCoin s.2.1 s.2.2)) / (wTotal s / 2) : ℝ) : ℂ), 0;
        0, ((Complex.normSq (cpart false (weakCoin s.2.1 s.2.2)) / (wTotal s / 2) : ℝ) : ℂ)] ∧
    (Complex.normSq (cpart true (weakCoin s.2.1 s.2.2)) / (wTotal s / 2) = 1 / 3 ∨
      Complex.normSq (cpart true (weakCoin s.2.1 s.2.2)) / (wTotal s / 2) = 2 / 3) := by
  obtain ⟨e0, e1', -, -⟩ := gadgetRaw_K (wAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (wAxis s.2.1)) s.2.2
    (weakCoin s.2.1 s.2.2) (scale (wTotal s)) s
  have hT := wTotal_pos s
  have hr := normSq_scale (wTotal s) hT
  obtain ⟨-, -, hw⟩ := weakCoin_fit s.2.1 s.2.2
  have hB0 := Complex.normSq_nonneg (cpart false (weakCoin s.2.1 s.2.2))
  refine ⟨?_, ?_⟩
  · rw [e0, e1', gadget_K0, gadget_K1]
    simp only [smul_smul, smul_ct_mul_self, Complex.normSq_mul, APFSib.WorldInst.normSq_I_pow, mul_one]
    rw [diag_ct_mul_self, diag_ct_mul_self, normSq_IB, Complex.normSq_neg, normSq_IB]
    have hs : Complex.normSq (scale (wTotal s)) = 1 / wTotal s := by
      rw [eq_div_iff hT.ne']; exact hr
    rw [hs]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
  · have hA0 := Complex.normSq_pos.mpr (weakCoin_fit s.2.1 s.2.2).1
    have hB1 := Complex.normSq_pos.mpr (weakCoin_fit s.2.1 s.2.2).2.1
    unfold wTotal
    rcases hw with h | h
    · right; rw [h]; field_simp; ring
    · left; rw [← h]; field_simp; ring

end APFSib.WeakGadget
