/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 296, 2026-11-29; not gated, not reviewed)
name: APFOne_under_the_tube_form_from_context_2_at_each_class_place_the_quarter_words_branches_with_a_quarter_coin_on_the_partner_each_a_gaussian_matrix_on_the_carriers_number
title: Under the tube form, from context 2, at each of the four class places: every branch of the quarter word, with the partner holding Sib's quarter coin for that context and place; on each miss the number is on the partner and on each success on the carrier, each a Gaussian matrix applied to the carrier's number
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 12:07 Pacific: "Proceed". The split of Sib's MSG_227, agreed in this
 seat's MSG_229. This seat's NOTE of 11:48 (the exact run outside Lean that this file types). Sib's x-reading file
 of 11:26 (row 148: quarter_coin_cK_xy0, the coins used here as the partner's number) and her call-67 file (row
 144), with its rfl lemmas w1 to wn3, used here as local simp lemmas. Def_APFOne_TheQuarterWordAsAnInstrumentTheJointAfterTheMarkAndTheCarriersFourTicksAndAfterThePartnersTick (this
 pass).
status: Theorems about the quarter-turn one world as filed, under the tube form, by computation. Nothing is derived
 from the inputs.
statement: in words.
 1. (miss_c2_P_side_offset) For each class place P, each side of the mark and each of the eight places where
    the two fields part: after qwFour, the joint at the carrier's place there and the partner at P has the first
    way on one side only, and the partner's number is a named Gaussian matrix applied to v.
 2. (succ_c2_P_side_offset_ahead, _behind) For each of the four places where the fields meet and each of the
    partner's two places after its tick: after qwMeet, the joint there has the partner on one side only, and the
    carrier's number is a named Gaussian matrix applied to v.
note: These are 32 branches at each class place: 16 misses and 16 successes. The exact run of 11:48 finds the sum of
 KᴴK over them 48 times one, the successes of weight 32 out of 48, each a multiple of D(α) Q D(±1) for one balanced Q,
 and the misses D(γ) or swapSides D(γ) times a unit; those sums and shapes, and that the joint is nought at every
 other pair of places, are not typed here. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_under_the_tube_form_from_context_0_at_each_class_place_the_quarter_words_branches_with_a_quarter_coin_on_the_partner_each_a_gaussian_matrix_on_the_carriers_number

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFBridge
open scoped Matrix

namespace APFOne.QuarterWord

attribute [local simp] APFSib.XReading.w1 APFSib.XReading.w2 APFSib.XReading.w3 APFSib.XReading.wn1
  APFSib.XReading.wn2 APFSib.XReading.wn3


/-! ## Class place (0, 0, 0), the partner holding Sib's coin for context 2 -/


/-- Miss: context 2, class place ⟨0, 0, 0⟩, the mark on the same side, the carrier read at ⟨-2, -1, -1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨0, 0, 0⟩. -/
theorem miss_c2_000_same_m2_m1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-2, -1, -1⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-2, -1, -1⟩ ⟨0, 0, 0⟩).2 = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-2, -1, -1⟩ ⟨0, 0, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨0, 0, 0⟩, the mark on the same side, the carrier read at ⟨-2, -1, 1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨0, 0, 0⟩. -/
theorem miss_c2_000_same_m2_m1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-2, -1, 1⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-2, -1, 1⟩ ⟨0, 0, 0⟩).2 = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-2, -1, 1⟩ ⟨0, 0, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨0, 0, 0⟩, the mark on the same side, the carrier read at ⟨-2, 1, -1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨0, 0, 0⟩. -/
theorem miss_c2_000_same_m2_p1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-2, 1, -1⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-2, 1, -1⟩ ⟨0, 0, 0⟩).2 = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-2, 1, -1⟩ ⟨0, 0, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨0, 0, 0⟩, the mark on the same side, the carrier read at ⟨-2, 1, 1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨0, 0, 0⟩. -/
theorem miss_c2_000_same_m2_p1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-2, 1, 1⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-2, 1, 1⟩ ⟨0, 0, 0⟩).2 = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-2, 1, 1⟩ ⟨0, 0, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Success: context 2, class place ⟨0, 0, 0⟩, the mark on the same side, the carrier read at ⟨0, -1, -1⟩, the partner's tick, the partner read at ⟨0, 1, 0⟩, on its side with the axis. -/
theorem succ_c2_000_same_0_m1_m1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, 1, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, 1, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, 1, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, 1, 0⟩).2] = !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, 1, 0⟩ = (⟨(⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨0, 0, 0⟩, the mark on the same side, the carrier read at ⟨0, -1, -1⟩, the partner's tick, the partner read at ⟨0, -1, 0⟩, on its side against the axis. -/
theorem succ_c2_000_same_0_m1_m1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, -1, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, -1, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, -1, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, -1, 0⟩).2] = !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, -1, 0⟩ = (⟨0, 0, (⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Success: context 2, class place ⟨0, 0, 0⟩, the mark on the same side, the carrier read at ⟨0, -1, 1⟩, the partner's tick, the partner read at ⟨0, 1, 0⟩, on its side with the axis. -/
theorem succ_c2_000_same_0_m1_p1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, 1, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, 1, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, 1, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, 1, 0⟩).2] = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, 1, 0⟩ = (⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨0, 0, 0⟩, the mark on the same side, the carrier read at ⟨0, -1, 1⟩, the partner's tick, the partner read at ⟨0, -1, 0⟩, on its side against the axis. -/
theorem succ_c2_000_same_0_m1_p1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, -1, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, -1, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, -1, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, -1, 0⟩).2] = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, -1, 0⟩ = (⟨0, 0, (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Success: context 2, class place ⟨0, 0, 0⟩, the mark on the same side, the carrier read at ⟨0, 1, -1⟩, the partner's tick, the partner read at ⟨0, 1, 0⟩, on its side with the axis. -/
theorem succ_c2_000_same_0_p1_m1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, 1, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, 1, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, 1, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, 1, 0⟩).2] = !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, 1, 0⟩ = (⟨(⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨0, 0, 0⟩, the mark on the same side, the carrier read at ⟨0, 1, -1⟩, the partner's tick, the partner read at ⟨0, -1, 0⟩, on its side against the axis. -/
theorem succ_c2_000_same_0_p1_m1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, -1, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, -1, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, -1, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, -1, 0⟩).2] = !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, -1, 0⟩ = (⟨0, 0, (⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact post_against _ _ _ _ v

/-- Success: context 2, class place ⟨0, 0, 0⟩, the mark on the same side, the carrier read at ⟨0, 1, 1⟩, the partner's tick, the partner read at ⟨0, 1, 0⟩, on its side with the axis. -/
theorem succ_c2_000_same_0_p1_p1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, 1, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, 1, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, 1, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, 1, 0⟩).2] = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, 1, 0⟩ = (⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨0, 0, 0⟩, the mark on the same side, the carrier read at ⟨0, 1, 1⟩, the partner's tick, the partner read at ⟨0, -1, 0⟩, on its side against the axis. -/
theorem succ_c2_000_same_0_p1_p1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, -1, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, -1, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, -1, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, -1, 0⟩).2] = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, -1, 0⟩ = (⟨0, 0, (⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Miss: context 2, class place ⟨0, 0, 0⟩, the mark on the same side, the carrier read at ⟨2, -1, -1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨0, 0, 0⟩. -/
theorem miss_c2_000_same_p2_m1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, -1, -1⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, -1, -1⟩ ⟨0, 0, 0⟩).1 = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, -1, -1⟩ ⟨0, 0, 0⟩ = (⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨0, 0, 0⟩, the mark on the same side, the carrier read at ⟨2, -1, 1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨0, 0, 0⟩. -/
theorem miss_c2_000_same_p2_m1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, -1, 1⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, -1, 1⟩ ⟨0, 0, 0⟩).1 = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, -1, 1⟩ ⟨0, 0, 0⟩ = (⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨0, 0, 0⟩, the mark on the same side, the carrier read at ⟨2, 1, -1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨0, 0, 0⟩. -/
theorem miss_c2_000_same_p2_p1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, 1, -1⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, 1, -1⟩ ⟨0, 0, 0⟩).1 = !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, 1, -1⟩ ⟨0, 0, 0⟩ = (⟨(⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨0, 0, 0⟩, the mark on the same side, the carrier read at ⟨2, 1, 1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨0, 0, 0⟩. -/
theorem miss_c2_000_same_p2_p1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, 1, 1⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, 1, 1⟩ ⟨0, 0, 0⟩).1 = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨2, 1, 1⟩ ⟨0, 0, 0⟩ = (⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨0, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨-2, -1, -1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨0, 0, 0⟩. -/
theorem miss_c2_000_opp_m2_m1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-2, -1, -1⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-2, -1, -1⟩ ⟨0, 0, 0⟩).2 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-2, -1, -1⟩ ⟨0, 0, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z,
       (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨0, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨-2, -1, 1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨0, 0, 0⟩. -/
theorem miss_c2_000_opp_m2_m1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-2, -1, 1⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-2, -1, 1⟩ ⟨0, 0, 0⟩).2 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-2, -1, 1⟩ ⟨0, 0, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z,
       (⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨0, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨-2, 1, -1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨0, 0, 0⟩. -/
theorem miss_c2_000_opp_m2_p1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-2, 1, -1⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-2, 1, -1⟩ ⟨0, 0, 0⟩).2 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-2, 1, -1⟩ ⟨0, 0, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z,
       (⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨0, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨-2, 1, 1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨0, 0, 0⟩. -/
theorem miss_c2_000_opp_m2_p1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-2, 1, 1⟩ ⟨0, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-2, 1, 1⟩ ⟨0, 0, 0⟩).2 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-2, 1, 1⟩ ⟨0, 0, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z,
       (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Success: context 2, class place ⟨0, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨0, -1, -1⟩, the partner's tick, the partner read at ⟨0, 1, 0⟩, on its side with the axis. -/
theorem succ_c2_000_opp_0_m1_m1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, 1, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, 1, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, 1, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, 1, 0⟩).2] = !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, 1, 0⟩ = (⟨(⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨0, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨0, -1, -1⟩, the partner's tick, the partner read at ⟨0, -1, 0⟩, on its side against the axis. -/
theorem succ_c2_000_opp_0_m1_m1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, -1, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, -1, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, -1, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, -1, 0⟩).2] = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, -1⟩ ⟨0, -1, 0⟩ = (⟨0, 0, (⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Success: context 2, class place ⟨0, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨0, -1, 1⟩, the partner's tick, the partner read at ⟨0, 1, 0⟩, on its side with the axis. -/
theorem succ_c2_000_opp_0_m1_p1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, 1, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, 1, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, 1, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, 1, 0⟩).2] = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, 1, 0⟩ = (⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨0, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨0, -1, 1⟩, the partner's tick, the partner read at ⟨0, -1, 0⟩, on its side against the axis. -/
theorem succ_c2_000_opp_0_m1_p1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, -1, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, -1, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, -1, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, -1, 0⟩).2] = !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, -1, 1⟩ ⟨0, -1, 0⟩ = (⟨0, 0, (⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Success: context 2, class place ⟨0, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨0, 1, -1⟩, the partner's tick, the partner read at ⟨0, 1, 0⟩, on its side with the axis. -/
theorem succ_c2_000_opp_0_p1_m1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, 1, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, 1, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, 1, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, 1, 0⟩).2] = !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, 1, 0⟩ = (⟨(⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨0, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨0, 1, -1⟩, the partner's tick, the partner read at ⟨0, -1, 0⟩, on its side against the axis. -/
theorem succ_c2_000_opp_0_p1_m1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, -1, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, -1, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, -1, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, -1, 0⟩).2] = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, -1⟩ ⟨0, -1, 0⟩ = (⟨0, 0, (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Success: context 2, class place ⟨0, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨0, 1, 1⟩, the partner's tick, the partner read at ⟨0, 1, 0⟩, on its side with the axis. -/
theorem succ_c2_000_opp_0_p1_p1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, 1, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, 1, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, 1, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, 1, 0⟩).2] = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, 1, 0⟩ = (⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨0, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨0, 1, 1⟩, the partner's tick, the partner read at ⟨0, -1, 0⟩, on its side against the axis. -/
theorem succ_c2_000_opp_0_p1_p1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, -1, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, -1, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, -1, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, -1, 0⟩).2] = !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨0, 1, 1⟩ ⟨0, -1, 0⟩ = (⟨0, 0, (⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Miss: context 2, class place ⟨0, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨2, -1, -1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨0, 0, 0⟩. -/
theorem miss_c2_000_opp_p2_m1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, -1, -1⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, -1, -1⟩ ⟨0, 0, 0⟩).1 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, -1, -1⟩ ⟨0, 0, 0⟩ = (⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z,
       (⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨0, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨2, -1, 1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨0, 0, 0⟩. -/
theorem miss_c2_000_opp_p2_m1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, -1, 1⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, -1, 1⟩ ⟨0, 0, 0⟩).1 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, -1, 1⟩ ⟨0, 0, 0⟩ = (⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z,
       (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨0, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨2, 1, -1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨0, 0, 0⟩. -/
theorem miss_c2_000_opp_p2_p1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, 1, -1⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, 1, -1⟩ ⟨0, 0, 0⟩).1 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, 1, -1⟩ ⟨0, 0, 0⟩ = (⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z,
       (⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨0, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨2, 1, 1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨0, 0, 0⟩. -/
theorem miss_c2_000_opp_p2_p1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, 1, 1⟩ ⟨0, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, 1, 1⟩ ⟨0, 0, 0⟩).1 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨2, 1, 1⟩ ⟨0, 0, 0⟩ = (⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z,
       (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-! ## Class place (1, 0, 0), the partner holding Sib's coin for context 2 -/


/-- Miss: context 2, class place ⟨1, 0, 0⟩, the mark on the same side, the carrier read at ⟨-1, -1, -1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨1, 0, 0⟩. -/
theorem miss_c2_100_same_m2_m1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, -1, -1⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, -1, -1⟩ ⟨1, 0, 0⟩).2 = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, -1, -1⟩ ⟨1, 0, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨1, 0, 0⟩, the mark on the same side, the carrier read at ⟨-1, -1, 1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨1, 0, 0⟩. -/
theorem miss_c2_100_same_m2_m1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, -1, 1⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, -1, 1⟩ ⟨1, 0, 0⟩).2 = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, -1, 1⟩ ⟨1, 0, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨1, 0, 0⟩, the mark on the same side, the carrier read at ⟨-1, 1, -1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨1, 0, 0⟩. -/
theorem miss_c2_100_same_m2_p1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 1, -1⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 1, -1⟩ ⟨1, 0, 0⟩).2 = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 1, -1⟩ ⟨1, 0, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨1, 0, 0⟩, the mark on the same side, the carrier read at ⟨-1, 1, 1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨1, 0, 0⟩. -/
theorem miss_c2_100_same_m2_p1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 1, 1⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 1, 1⟩ ⟨1, 0, 0⟩).2 = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨-1, 1, 1⟩ ⟨1, 0, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Success: context 2, class place ⟨1, 0, 0⟩, the mark on the same side, the carrier read at ⟨1, -1, -1⟩, the partner's tick, the partner read at ⟨1, 1, 0⟩, on its side with the axis. -/
theorem succ_c2_100_same_0_m1_m1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, 1, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, 1, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, 1, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, 1, 0⟩).2] = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, 1, 0⟩ = (⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨1, 0, 0⟩, the mark on the same side, the carrier read at ⟨1, -1, -1⟩, the partner's tick, the partner read at ⟨1, -1, 0⟩, on its side against the axis. -/
theorem succ_c2_100_same_0_m1_m1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, -1, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, -1, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, -1, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, -1, 0⟩).2] = !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, -1, 0⟩ = (⟨0, 0, (⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Success: context 2, class place ⟨1, 0, 0⟩, the mark on the same side, the carrier read at ⟨1, -1, 1⟩, the partner's tick, the partner read at ⟨1, 1, 0⟩, on its side with the axis. -/
theorem succ_c2_100_same_0_m1_p1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, 1, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, 1, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, 1, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, 1, 0⟩).2] = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, 1, 0⟩ = (⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨1, 0, 0⟩, the mark on the same side, the carrier read at ⟨1, -1, 1⟩, the partner's tick, the partner read at ⟨1, -1, 0⟩, on its side against the axis. -/
theorem succ_c2_100_same_0_m1_p1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, -1, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, -1, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, -1, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, -1, 0⟩).2] = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, -1, 0⟩ = (⟨0, 0, (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Success: context 2, class place ⟨1, 0, 0⟩, the mark on the same side, the carrier read at ⟨1, 1, -1⟩, the partner's tick, the partner read at ⟨1, 1, 0⟩, on its side with the axis. -/
theorem succ_c2_100_same_0_p1_m1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, 1, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, 1, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, 1, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, 1, 0⟩).2] = !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, 1, 0⟩ = (⟨(⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨1, 0, 0⟩, the mark on the same side, the carrier read at ⟨1, 1, -1⟩, the partner's tick, the partner read at ⟨1, -1, 0⟩, on its side against the axis. -/
theorem succ_c2_100_same_0_p1_m1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, -1, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, -1, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, -1, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, -1, 0⟩).2] = !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, -1, 0⟩ = (⟨0, 0, (⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact post_against _ _ _ _ v

/-- Success: context 2, class place ⟨1, 0, 0⟩, the mark on the same side, the carrier read at ⟨1, 1, 1⟩, the partner's tick, the partner read at ⟨1, 1, 0⟩, on its side with the axis. -/
theorem succ_c2_100_same_0_p1_p1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, 1, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, 1, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, 1, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, 1, 0⟩).2] = !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, 1, 0⟩ = (⟨(⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨1, 0, 0⟩, the mark on the same side, the carrier read at ⟨1, 1, 1⟩, the partner's tick, the partner read at ⟨1, -1, 0⟩, on its side against the axis. -/
theorem succ_c2_100_same_0_p1_p1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, -1, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, -1, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, -1, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, -1, 0⟩).2] = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, -1, 0⟩ = (⟨0, 0, (⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Miss: context 2, class place ⟨1, 0, 0⟩, the mark on the same side, the carrier read at ⟨3, -1, -1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨1, 0, 0⟩. -/
theorem miss_c2_100_same_p2_m1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨3, -1, -1⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨3, -1, -1⟩ ⟨1, 0, 0⟩).1 = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨3, -1, -1⟩ ⟨1, 0, 0⟩ = (⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨1, 0, 0⟩, the mark on the same side, the carrier read at ⟨3, -1, 1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨1, 0, 0⟩. -/
theorem miss_c2_100_same_p2_m1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨3, -1, 1⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨3, -1, 1⟩ ⟨1, 0, 0⟩).1 = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨3, -1, 1⟩ ⟨1, 0, 0⟩ = (⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨1, 0, 0⟩, the mark on the same side, the carrier read at ⟨3, 1, -1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨1, 0, 0⟩. -/
theorem miss_c2_100_same_p2_p1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨3, 1, -1⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨3, 1, -1⟩ ⟨1, 0, 0⟩).1 = !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨3, 1, -1⟩ ⟨1, 0, 0⟩ = (⟨(⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨1, 0, 0⟩, the mark on the same side, the carrier read at ⟨3, 1, 1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨1, 0, 0⟩. -/
theorem miss_c2_100_same_p2_p1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨3, 1, 1⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨3, 1, 1⟩ ⟨1, 0, 0⟩).1 = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ true v ⟨0, 1, 1, 0⟩ ⟨3, 1, 1⟩ ⟨1, 0, 0⟩ = (⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨1, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨-1, -1, -1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨1, 0, 0⟩. -/
theorem miss_c2_100_opp_m2_m1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, -1, -1⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, -1, -1⟩ ⟨1, 0, 0⟩).2 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, -1, -1⟩ ⟨1, 0, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z,
       (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨1, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨-1, -1, 1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨1, 0, 0⟩. -/
theorem miss_c2_100_opp_m2_m1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, -1, 1⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, -1, 1⟩ ⟨1, 0, 0⟩).2 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, -1, 1⟩ ⟨1, 0, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z,
       (⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨1, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨-1, 1, -1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨1, 0, 0⟩. -/
theorem miss_c2_100_opp_m2_p1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 1, -1⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 1, -1⟩ ⟨1, 0, 0⟩).2 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 1, -1⟩ ⟨1, 0, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z,
       (⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨1, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨-1, 1, 1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨1, 0, 0⟩. -/
theorem miss_c2_100_opp_m2_p1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 1, 1⟩ ⟨1, 0, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 1, 1⟩ ⟨1, 0, 0⟩).2 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨-1, 1, 1⟩ ⟨1, 0, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z,
       (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Success: context 2, class place ⟨1, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨1, -1, -1⟩, the partner's tick, the partner read at ⟨1, 1, 0⟩, on its side with the axis. -/
theorem succ_c2_100_opp_0_m1_m1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, 1, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, 1, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, 1, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, 1, 0⟩).2] = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, 1, 0⟩ = (⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨1, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨1, -1, -1⟩, the partner's tick, the partner read at ⟨1, -1, 0⟩, on its side against the axis. -/
theorem succ_c2_100_opp_0_m1_m1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, -1, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, -1, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, -1, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, -1, 0⟩).2] = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, -1⟩ ⟨1, -1, 0⟩ = (⟨0, 0, (⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Success: context 2, class place ⟨1, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨1, -1, 1⟩, the partner's tick, the partner read at ⟨1, 1, 0⟩, on its side with the axis. -/
theorem succ_c2_100_opp_0_m1_p1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, 1, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, 1, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, 1, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, 1, 0⟩).2] = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, 1, 0⟩ = (⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨1, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨1, -1, 1⟩, the partner's tick, the partner read at ⟨1, -1, 0⟩, on its side against the axis. -/
theorem succ_c2_100_opp_0_m1_p1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, -1, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, -1, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, -1, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, -1, 0⟩).2] = !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, -1, 1⟩ ⟨1, -1, 0⟩ = (⟨0, 0, (⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Success: context 2, class place ⟨1, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨1, 1, -1⟩, the partner's tick, the partner read at ⟨1, 1, 0⟩, on its side with the axis. -/
theorem succ_c2_100_opp_0_p1_m1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, 1, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, 1, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, 1, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, 1, 0⟩).2] = !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, 1, 0⟩ = (⟨(⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨1, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨1, 1, -1⟩, the partner's tick, the partner read at ⟨1, -1, 0⟩, on its side against the axis. -/
theorem succ_c2_100_opp_0_p1_m1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, -1, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, -1, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, -1, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, -1, 0⟩).2] = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, -1⟩ ⟨1, -1, 0⟩ = (⟨0, 0, (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Success: context 2, class place ⟨1, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨1, 1, 1⟩, the partner's tick, the partner read at ⟨1, 1, 0⟩, on its side with the axis. -/
theorem succ_c2_100_opp_0_p1_p1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, 1, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, 1, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, 1, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, 1, 0⟩).2] = !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, 1, 0⟩ = (⟨(⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨1, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨1, 1, 1⟩, the partner's tick, the partner read at ⟨1, -1, 0⟩, on its side against the axis. -/
theorem succ_c2_100_opp_0_p1_p1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, -1, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, -1, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, -1, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, -1, 0⟩).2] = !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨1, 1, 1⟩ ⟨1, -1, 0⟩ = (⟨0, 0, (⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Miss: context 2, class place ⟨1, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨3, -1, -1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨1, 0, 0⟩. -/
theorem miss_c2_100_opp_p2_m1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨3, -1, -1⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨3, -1, -1⟩ ⟨1, 0, 0⟩).1 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨3, -1, -1⟩ ⟨1, 0, 0⟩ = (⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z,
       (⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨1, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨3, -1, 1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨1, 0, 0⟩. -/
theorem miss_c2_100_opp_p2_m1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨3, -1, 1⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨3, -1, 1⟩ ⟨1, 0, 0⟩).1 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨3, -1, 1⟩ ⟨1, 0, 0⟩ = (⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z,
       (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨1, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨3, 1, -1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨1, 0, 0⟩. -/
theorem miss_c2_100_opp_p2_p1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨3, 1, -1⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨3, 1, -1⟩ ⟨1, 0, 0⟩).1 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨3, 1, -1⟩ ⟨1, 0, 0⟩ = (⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z,
       (⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨1, 0, 0⟩, the mark on opposite sides, the carrier read at ⟨3, 1, 1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨1, 0, 0⟩. -/
theorem miss_c2_100_opp_p2_p1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨3, 1, 1⟩ ⟨1, 0, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨3, 1, 1⟩ ⟨1, 0, 0⟩).1 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 0, 0⟩ false v ⟨0, 1, 1, 0⟩ ⟨3, 1, 1⟩ ⟨1, 0, 0⟩ = (⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z,
       (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-! ## Class place (0, 1, 0), the partner holding Sib's coin for context 2 -/


/-- Miss: context 2, class place ⟨0, 1, 0⟩, the mark on the same side, the carrier read at ⟨-2, 0, -1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨0, 1, 0⟩. -/
theorem miss_c2_010_same_m2_m1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-2, 0, -1⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-2, 0, -1⟩ ⟨0, 1, 0⟩).2 = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-2, 0, -1⟩ ⟨0, 1, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨0, 1, 0⟩, the mark on the same side, the carrier read at ⟨-2, 0, 1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨0, 1, 0⟩. -/
theorem miss_c2_010_same_m2_m1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-2, 0, 1⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-2, 0, 1⟩ ⟨0, 1, 0⟩).2 = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-2, 0, 1⟩ ⟨0, 1, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨0, 1, 0⟩, the mark on the same side, the carrier read at ⟨-2, 2, -1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨0, 1, 0⟩. -/
theorem miss_c2_010_same_m2_p1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-2, 2, -1⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-2, 2, -1⟩ ⟨0, 1, 0⟩).2 = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-2, 2, -1⟩ ⟨0, 1, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨0, 1, 0⟩, the mark on the same side, the carrier read at ⟨-2, 2, 1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨0, 1, 0⟩. -/
theorem miss_c2_010_same_m2_p1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-2, 2, 1⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-2, 2, 1⟩ ⟨0, 1, 0⟩).2 = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-2, 2, 1⟩ ⟨0, 1, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Success: context 2, class place ⟨0, 1, 0⟩, the mark on the same side, the carrier read at ⟨0, 0, -1⟩, the partner's tick, the partner read at ⟨0, 2, 0⟩, on its side with the axis. -/
theorem succ_c2_010_same_0_m1_m1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 2, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 2, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 2, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 2, 0⟩).2] = !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 2, 0⟩ = (⟨(⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨0, 1, 0⟩, the mark on the same side, the carrier read at ⟨0, 0, -1⟩, the partner's tick, the partner read at ⟨0, 0, 0⟩, on its side against the axis. -/
theorem succ_c2_010_same_0_m1_m1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 0, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 0, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 0, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 0, 0⟩).2] = !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 0, 0⟩ = (⟨0, 0, (⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Success: context 2, class place ⟨0, 1, 0⟩, the mark on the same side, the carrier read at ⟨0, 0, 1⟩, the partner's tick, the partner read at ⟨0, 2, 0⟩, on its side with the axis. -/
theorem succ_c2_010_same_0_m1_p1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 2, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 2, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 2, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 2, 0⟩).2] = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, -1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 2, 0⟩ = (⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨0, 1, 0⟩, the mark on the same side, the carrier read at ⟨0, 0, 1⟩, the partner's tick, the partner read at ⟨0, 0, 0⟩, on its side against the axis. -/
theorem succ_c2_010_same_0_m1_p1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 0, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 0, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 0, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 0, 0⟩).2] = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 0, 0⟩ = (⟨0, 0, (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Success: context 2, class place ⟨0, 1, 0⟩, the mark on the same side, the carrier read at ⟨0, 2, -1⟩, the partner's tick, the partner read at ⟨0, 2, 0⟩, on its side with the axis. -/
theorem succ_c2_010_same_0_p1_m1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 2, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 2, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 2, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 2, 0⟩).2] = !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 2, 0⟩ = (⟨(⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨0, 1, 0⟩, the mark on the same side, the carrier read at ⟨0, 2, -1⟩, the partner's tick, the partner read at ⟨0, 0, 0⟩, on its side against the axis. -/
theorem succ_c2_010_same_0_p1_m1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 0, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 0, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 0, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 0, 0⟩).2] = !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 0, 0⟩ = (⟨0, 0, (⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Success: context 2, class place ⟨0, 1, 0⟩, the mark on the same side, the carrier read at ⟨0, 2, 1⟩, the partner's tick, the partner read at ⟨0, 2, 0⟩, on its side with the axis. -/
theorem succ_c2_010_same_0_p1_p1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 2, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 2, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 2, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 2, 0⟩).2] = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, -1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 2, 0⟩ = (⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨0, 1, 0⟩, the mark on the same side, the carrier read at ⟨0, 2, 1⟩, the partner's tick, the partner read at ⟨0, 0, 0⟩, on its side against the axis. -/
theorem succ_c2_010_same_0_p1_p1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 0, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 0, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 0, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 0, 0⟩).2] = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 0, 0⟩ = (⟨0, 0, (⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Miss: context 2, class place ⟨0, 1, 0⟩, the mark on the same side, the carrier read at ⟨2, 0, -1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨0, 1, 0⟩. -/
theorem miss_c2_010_same_p2_m1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨2, 0, -1⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨2, 0, -1⟩ ⟨0, 1, 0⟩).1 = !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨2, 0, -1⟩ ⟨0, 1, 0⟩ = (⟨(⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨0, 1, 0⟩, the mark on the same side, the carrier read at ⟨2, 0, 1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨0, 1, 0⟩. -/
theorem miss_c2_010_same_p2_m1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨2, 0, 1⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨2, 0, 1⟩ ⟨0, 1, 0⟩).1 = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨2, 0, 1⟩ ⟨0, 1, 0⟩ = (⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨0, 1, 0⟩, the mark on the same side, the carrier read at ⟨2, 2, -1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨0, 1, 0⟩. -/
theorem miss_c2_010_same_p2_p1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨2, 2, -1⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨2, 2, -1⟩ ⟨0, 1, 0⟩).1 = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨2, 2, -1⟩ ⟨0, 1, 0⟩ = (⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨0, 1, 0⟩, the mark on the same side, the carrier read at ⟨2, 2, 1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨0, 1, 0⟩. -/
theorem miss_c2_010_same_p2_p1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨2, 2, 1⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨2, 2, 1⟩ ⟨0, 1, 0⟩).1 = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨2, 2, 1⟩ ⟨0, 1, 0⟩ = (⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨0, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨-2, 0, -1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨0, 1, 0⟩. -/
theorem miss_c2_010_opp_m2_m1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-2, 0, -1⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-2, 0, -1⟩ ⟨0, 1, 0⟩).2 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-2, 0, -1⟩ ⟨0, 1, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z,
       (⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨0, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨-2, 0, 1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨0, 1, 0⟩. -/
theorem miss_c2_010_opp_m2_m1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-2, 0, 1⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-2, 0, 1⟩ ⟨0, 1, 0⟩).2 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-2, 0, 1⟩ ⟨0, 1, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨0, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨-2, 2, -1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨0, 1, 0⟩. -/
theorem miss_c2_010_opp_m2_p1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-2, 2, -1⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-2, 2, -1⟩ ⟨0, 1, 0⟩).2 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-2, 2, -1⟩ ⟨0, 1, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨0, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨-2, 2, 1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨0, 1, 0⟩. -/
theorem miss_c2_010_opp_m2_p1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-2, 2, 1⟩ ⟨0, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-2, 2, 1⟩ ⟨0, 1, 0⟩).2 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-2, 2, 1⟩ ⟨0, 1, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z,
       (⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Success: context 2, class place ⟨0, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨0, 0, -1⟩, the partner's tick, the partner read at ⟨0, 2, 0⟩, on its side with the axis. -/
theorem succ_c2_010_opp_0_m1_m1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 2, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 2, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 2, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 2, 0⟩).2] = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, -1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 2, 0⟩ = (⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨0, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨0, 0, -1⟩, the partner's tick, the partner read at ⟨0, 0, 0⟩, on its side against the axis. -/
theorem succ_c2_010_opp_0_m1_m1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 0, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 0, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 0, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 0, 0⟩).2] = !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, -1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, -1⟩ ⟨0, 0, 0⟩ = (⟨0, 0, (⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Success: context 2, class place ⟨0, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨0, 0, 1⟩, the partner's tick, the partner read at ⟨0, 2, 0⟩, on its side with the axis. -/
theorem succ_c2_010_opp_0_m1_p1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 2, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 2, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 2, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 2, 0⟩).2] = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 2, 0⟩ = (⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨0, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨0, 0, 1⟩, the partner's tick, the partner read at ⟨0, 0, 0⟩, on its side against the axis. -/
theorem succ_c2_010_opp_0_m1_p1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 0, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 0, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 0, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 0, 0⟩).2] = !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 0, 1⟩ ⟨0, 0, 0⟩ = (⟨0, 0, (⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Success: context 2, class place ⟨0, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨0, 2, -1⟩, the partner's tick, the partner read at ⟨0, 2, 0⟩, on its side with the axis. -/
theorem succ_c2_010_opp_0_p1_m1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 2, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 2, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 2, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 2, 0⟩).2] = !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 2, 0⟩ = (⟨(⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨0, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨0, 2, -1⟩, the partner's tick, the partner read at ⟨0, 0, 0⟩, on its side against the axis. -/
theorem succ_c2_010_opp_0_p1_m1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 0, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 0, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 0, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 0, 0⟩).2] = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, -1⟩ ⟨0, 0, 0⟩ = (⟨0, 0, (⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Success: context 2, class place ⟨0, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨0, 2, 1⟩, the partner's tick, the partner read at ⟨0, 2, 0⟩, on its side with the axis. -/
theorem succ_c2_010_opp_0_p1_p1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 2, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 2, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 2, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 2, 0⟩).2] = !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 2, 0⟩ = (⟨(⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨0, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨0, 2, 1⟩, the partner's tick, the partner read at ⟨0, 0, 0⟩, on its side against the axis. -/
theorem succ_c2_010_opp_0_p1_p1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 0, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 0, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 0, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 0, 0⟩).2] = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨0, 2, 1⟩ ⟨0, 0, 0⟩ = (⟨0, 0, (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Miss: context 2, class place ⟨0, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨2, 0, -1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨0, 1, 0⟩. -/
theorem miss_c2_010_opp_p2_m1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨2, 0, -1⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨2, 0, -1⟩ ⟨0, 1, 0⟩).1 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨2, 0, -1⟩ ⟨0, 1, 0⟩ = (⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z,
       (⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨0, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨2, 0, 1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨0, 1, 0⟩. -/
theorem miss_c2_010_opp_p2_m1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨2, 0, 1⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨2, 0, 1⟩ ⟨0, 1, 0⟩).1 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨2, 0, 1⟩ ⟨0, 1, 0⟩ = (⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨0, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨2, 2, -1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨0, 1, 0⟩. -/
theorem miss_c2_010_opp_p2_p1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨2, 2, -1⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨2, 2, -1⟩ ⟨0, 1, 0⟩).1 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨2, 2, -1⟩ ⟨0, 1, 0⟩ = (⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z,
       (⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨0, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨2, 2, 1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨0, 1, 0⟩. -/
theorem miss_c2_010_opp_p2_p1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨2, 2, 1⟩ ⟨0, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨2, 2, 1⟩ ⟨0, 1, 0⟩).1 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨0, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨2, 2, 1⟩ ⟨0, 1, 0⟩ = (⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-! ## Class place (1, 1, 0), the partner holding Sib's coin for context 2 -/


/-- Miss: context 2, class place ⟨1, 1, 0⟩, the mark on the same side, the carrier read at ⟨-1, 0, -1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨1, 1, 0⟩. -/
theorem miss_c2_110_same_m2_m1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-1, 0, -1⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-1, 0, -1⟩ ⟨1, 1, 0⟩).2 = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-1, 0, -1⟩ ⟨1, 1, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨1, 1, 0⟩, the mark on the same side, the carrier read at ⟨-1, 0, 1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨1, 1, 0⟩. -/
theorem miss_c2_110_same_m2_m1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-1, 0, 1⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-1, 0, 1⟩ ⟨1, 1, 0⟩).2 = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-1, 0, 1⟩ ⟨1, 1, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨1, 1, 0⟩, the mark on the same side, the carrier read at ⟨-1, 2, -1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨1, 1, 0⟩. -/
theorem miss_c2_110_same_m2_p1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-1, 2, -1⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-1, 2, -1⟩ ⟨1, 1, 0⟩).2 = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-1, 2, -1⟩ ⟨1, 1, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨1, 1, 0⟩, the mark on the same side, the carrier read at ⟨-1, 2, 1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨1, 1, 0⟩. -/
theorem miss_c2_110_same_m2_p1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-1, 2, 1⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-1, 2, 1⟩ ⟨1, 1, 0⟩).2 = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨-1, 2, 1⟩ ⟨1, 1, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Success: context 2, class place ⟨1, 1, 0⟩, the mark on the same side, the carrier read at ⟨1, 0, -1⟩, the partner's tick, the partner read at ⟨1, 2, 0⟩, on its side with the axis. -/
theorem succ_c2_110_same_0_m1_m1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 2, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 2, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 2, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 2, 0⟩).2] = !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 2, 0⟩ = (⟨(⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨1, 1, 0⟩, the mark on the same side, the carrier read at ⟨1, 0, -1⟩, the partner's tick, the partner read at ⟨1, 0, 0⟩, on its side against the axis. -/
theorem succ_c2_110_same_0_m1_m1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 0, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 0, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 0, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 0, 0⟩).2] = !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 0, 0⟩ = (⟨0, 0, (⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Success: context 2, class place ⟨1, 1, 0⟩, the mark on the same side, the carrier read at ⟨1, 0, 1⟩, the partner's tick, the partner read at ⟨1, 2, 0⟩, on its side with the axis. -/
theorem succ_c2_110_same_0_m1_p1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 2, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 2, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 2, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 2, 0⟩).2] = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, -1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 2, 0⟩ = (⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨1, 1, 0⟩, the mark on the same side, the carrier read at ⟨1, 0, 1⟩, the partner's tick, the partner read at ⟨1, 0, 0⟩, on its side against the axis. -/
theorem succ_c2_110_same_0_m1_p1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 0, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 0, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 0, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 0, 0⟩).2] = !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 0, 0⟩ = (⟨0, 0, (⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Success: context 2, class place ⟨1, 1, 0⟩, the mark on the same side, the carrier read at ⟨1, 2, -1⟩, the partner's tick, the partner read at ⟨1, 2, 0⟩, on its side with the axis. -/
theorem succ_c2_110_same_0_p1_m1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 2, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 2, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 2, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 2, 0⟩).2] = !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 2, 0⟩ = (⟨(⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨1, 1, 0⟩, the mark on the same side, the carrier read at ⟨1, 2, -1⟩, the partner's tick, the partner read at ⟨1, 0, 0⟩, on its side against the axis. -/
theorem succ_c2_110_same_0_p1_m1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 0, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 0, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 0, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 0, 0⟩).2] = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, -1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 0, 0⟩ = (⟨0, 0, (⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Success: context 2, class place ⟨1, 1, 0⟩, the mark on the same side, the carrier read at ⟨1, 2, 1⟩, the partner's tick, the partner read at ⟨1, 2, 0⟩, on its side with the axis. -/
theorem succ_c2_110_same_0_p1_p1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 2, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 2, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 2, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 2, 0⟩).2] = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, -1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 2, 0⟩ = (⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨1, 1, 0⟩, the mark on the same side, the carrier read at ⟨1, 2, 1⟩, the partner's tick, the partner read at ⟨1, 0, 0⟩, on its side against the axis. -/
theorem succ_c2_110_same_0_p1_p1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 0, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 0, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 0, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 0, 0⟩).2] = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 0, 0⟩ = (⟨0, 0, (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Miss: context 2, class place ⟨1, 1, 0⟩, the mark on the same side, the carrier read at ⟨3, 0, -1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨1, 1, 0⟩. -/
theorem miss_c2_110_same_p2_m1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨3, 0, -1⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨3, 0, -1⟩ ⟨1, 1, 0⟩).1 = !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨3, 0, -1⟩ ⟨1, 1, 0⟩ = (⟨(⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨1, 1, 0⟩, the mark on the same side, the carrier read at ⟨3, 0, 1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨1, 1, 0⟩. -/
theorem miss_c2_110_same_p2_m1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨3, 0, 1⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨3, 0, 1⟩ ⟨1, 1, 0⟩).1 = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨3, 0, 1⟩ ⟨1, 1, 0⟩ = (⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨1, 1, 0⟩, the mark on the same side, the carrier read at ⟨3, 2, -1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨1, 1, 0⟩. -/
theorem miss_c2_110_same_p2_p1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨3, 2, -1⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨3, 2, -1⟩ ⟨1, 1, 0⟩).1 = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨3, 2, -1⟩ ⟨1, 1, 0⟩ = (⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨1, 1, 0⟩, the mark on the same side, the carrier read at ⟨3, 2, 1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨1, 1, 0⟩. -/
theorem miss_c2_110_same_p2_p1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨3, 2, 1⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨3, 2, 1⟩ ⟨1, 1, 0⟩).1 = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ true v ⟨0, 1, 0, 1⟩ ⟨3, 2, 1⟩ ⟨1, 1, 0⟩ = (⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨1, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨-1, 0, -1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨1, 1, 0⟩. -/
theorem miss_c2_110_opp_m2_m1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-1, 0, -1⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-1, 0, -1⟩ ⟨1, 1, 0⟩).2 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-1, 0, -1⟩ ⟨1, 1, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z,
       (⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨1, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨-1, 0, 1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨1, 1, 0⟩. -/
theorem miss_c2_110_opp_m2_m1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-1, 0, 1⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-1, 0, 1⟩ ⟨1, 1, 0⟩).2 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-1, 0, 1⟩ ⟨1, 1, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨1, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨-1, 2, -1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨1, 1, 0⟩. -/
theorem miss_c2_110_opp_m2_p1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-1, 2, -1⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-1, 2, -1⟩ ⟨1, 1, 0⟩).2 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-1, 2, -1⟩ ⟨1, 1, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨1, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨-1, 2, 1⟩. The first way is on its side against the axis, and the number is on the partner at ⟨1, 1, 0⟩. -/
theorem miss_c2_110_opp_m2_p1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-1, 2, 1⟩ ⟨1, 1, 0⟩).1 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-1, 2, 1⟩ ⟨1, 1, 0⟩).2 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨-1, 2, 1⟩ ⟨1, 1, 0⟩ = (⟨0, 0, 0, 0⟩,
      ⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z,
       (⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Success: context 2, class place ⟨1, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨1, 0, -1⟩, the partner's tick, the partner read at ⟨1, 2, 0⟩, on its side with the axis. -/
theorem succ_c2_110_opp_0_m1_m1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 2, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 2, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 2, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 2, 0⟩).2] = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, -1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 2, 0⟩ = (⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨1, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨1, 0, -1⟩, the partner's tick, the partner read at ⟨1, 0, 0⟩, on its side against the axis. -/
theorem succ_c2_110_opp_0_m1_m1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 0, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 0, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 0, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 0, 0⟩).2] = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, -1⟩ ⟨1, 0, 0⟩ = (⟨0, 0, (⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Success: context 2, class place ⟨1, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨1, 0, 1⟩, the partner's tick, the partner read at ⟨1, 2, 0⟩, on its side with the axis. -/
theorem succ_c2_110_opp_0_m1_p1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 2, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 2, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 2, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 2, 0⟩).2] = !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 2, 0⟩ = (⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨1, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨1, 0, 1⟩, the partner's tick, the partner read at ⟨1, 0, 0⟩, on its side against the axis. -/
theorem succ_c2_110_opp_0_m1_p1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 0, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 0, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 0, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 0, 0⟩).2] = !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨1, 0, 0⟩ = (⟨0, 0, (⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Success: context 2, class place ⟨1, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨1, 2, -1⟩, the partner's tick, the partner read at ⟨1, 2, 0⟩, on its side with the axis. -/
theorem succ_c2_110_opp_0_p1_m1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 2, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 2, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 2, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 2, 0⟩).2] = !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 2, 0⟩ = (⟨(⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨1, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨1, 2, -1⟩, the partner's tick, the partner read at ⟨1, 0, 0⟩, on its side against the axis. -/
theorem succ_c2_110_opp_0_p1_m1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 0, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 0, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 0, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 0, 0⟩).2] = !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, -1⟩ ⟨1, 0, 0⟩ = (⟨0, 0, (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Success: context 2, class place ⟨1, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨1, 2, 1⟩, the partner's tick, the partner read at ⟨1, 2, 0⟩, on its side with the axis. -/
theorem succ_c2_110_opp_0_p1_p1_ahead (v : Num4) :
    cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 2, 0⟩).1 = 0 ∧ cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 2, 0⟩).2 = 0 ∧
    ![cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 2, 0⟩).1, cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 2, 0⟩).2] = !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 2, 0⟩ = (⟨(⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z, 0, 0⟩,
      ⟨(⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_with _ _ _ _ v

/-- Success: context 2, class place ⟨1, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨1, 2, 1⟩, the partner's tick, the partner read at ⟨1, 0, 0⟩, on its side against the axis. -/
theorem succ_c2_110_opp_0_p1_p1_behind (v : Num4) :
    cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 0, 0⟩).1 = 0 ∧ cpart true (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 0, 0⟩).2 = 0 ∧
    ![cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 0, 0⟩).1, cpart false (APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 0, 0⟩).2] = !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 1⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwMeet 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨1, 0, 0⟩ = (⟨0, 0, (⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨1, 0⟩ : GaussianInt).re * v.y - (⟨1, 0⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨1, 0⟩ : GaussianInt).im * v.y + (⟨1, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, (⟨0, -1⟩ : GaussianInt).re * v.r - (⟨0, -1⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, -1⟩ : GaussianInt).im * v.r + (⟨0, -1⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z⟩) := by
    simp [APFOne.QuarterWord.qwMeet, APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickSecondThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
    omega
  rw [e]
  exact post_against _ _ _ _ v

/-- Miss: context 2, class place ⟨1, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨3, 0, -1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨1, 1, 0⟩. -/
theorem miss_c2_110_opp_p2_m1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨3, 0, -1⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨3, 0, -1⟩ ⟨1, 1, 0⟩).1 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨3, 0, -1⟩ ⟨1, 1, 0⟩ = (⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, 1⟩ : GaussianInt).re * v.y - (⟨0, 1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, 1⟩ : GaussianInt).im * v.y + (⟨0, 1⟩ : GaussianInt).re * v.z,
       (⟨1, 0⟩ : GaussianInt).re * v.r - (⟨1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨1, 0⟩ : GaussianInt).im * v.r + (⟨1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨1, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨3, 0, 1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨1, 1, 0⟩. -/
theorem miss_c2_110_opp_p2_m1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨3, 0, 1⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨3, 0, 1⟩ ⟨1, 1, 0⟩).1 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨3, 0, 1⟩ ⟨1, 1, 0⟩ = (⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨1, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨3, 2, -1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨1, 1, 0⟩. -/
theorem miss_c2_110_opp_p2_p1_m1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨3, 2, -1⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨3, 2, -1⟩ ⟨1, 1, 0⟩).1 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨3, 2, -1⟩ ⟨1, 1, 0⟩ = (⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨0, -1⟩ : GaussianInt).re * v.y - (⟨0, -1⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨0, -1⟩ : GaussianInt).im * v.y + (⟨0, -1⟩ : GaussianInt).re * v.z,
       (⟨-1, 0⟩ : GaussianInt).re * v.r - (⟨-1, 0⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨-1, 0⟩ : GaussianInt).im * v.r + (⟨-1, 0⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

/-- Miss: context 2, class place ⟨1, 1, 0⟩, the mark on opposite sides, the carrier read at ⟨3, 2, 1⟩. The first way is on its side with the axis, and the number is on the partner at ⟨1, 1, 0⟩. -/
theorem miss_c2_110_opp_p2_p1_p1 (v : Num4) :
    (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨3, 2, 1⟩ ⟨1, 1, 0⟩).2 = ⟨0, 0, 0, 0⟩ ∧
    vec (APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨3, 2, 1⟩ ⟨1, 1, 0⟩).1 = !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩] *ᵥ vec v := by
  have e : APFOne.QuarterWord.qwFour 2 ⟨1, 1, 0⟩ false v ⟨0, 1, 0, 1⟩ ⟨3, 2, 1⟩ ⟨1, 1, 0⟩ = (⟨(⟨0, 0⟩ : GaussianInt).re * v.r - (⟨0, 0⟩ : GaussianInt).im * v.x + (⟨-1, 0⟩ : GaussianInt).re * v.y - (⟨-1, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 0⟩ : GaussianInt).im * v.r + (⟨0, 0⟩ : GaussianInt).re * v.x + (⟨-1, 0⟩ : GaussianInt).im * v.y + (⟨-1, 0⟩ : GaussianInt).re * v.z,
       (⟨0, 1⟩ : GaussianInt).re * v.r - (⟨0, 1⟩ : GaussianInt).im * v.x + (⟨0, 0⟩ : GaussianInt).re * v.y - (⟨0, 0⟩ : GaussianInt).im * v.z,
       (⟨0, 1⟩ : GaussianInt).im * v.r + (⟨0, 1⟩ : GaussianInt).re * v.x + (⟨0, 0⟩ : GaussianInt).im * v.y + (⟨0, 0⟩ : GaussianInt).re * v.z⟩,
      ⟨0, 0, 0, 0⟩) := by
    simp [APFOne.QuarterWord.qwFour, APFOne.TicksAsWords.axesFrom, APFOne.TubeJoint.runFirst, tickFirstThrough, tickThrough, APFOne.TubeForm.tubeFormLinks, onlyAt, behind, ahead, trueFrom, APFPaper6.MarkWorld.relay, iPow, iTurn, turnInPlace, qmul, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.TwoWaysGrid.gainPair, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e]
  exact ⟨rfl, vec_gauss _ _ _ _ v⟩

end APFOne.QuarterWord
