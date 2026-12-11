/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 297, 2026-11-29; not gated, not reviewed)
name: APFOne_the_quarter_words_maps_moved_by_an_even_step_with_the_partners_coin_turned_are_each_turned_by_a_unit_and_with_the_second_way_carrying_they_are_the_same
title: The quarter word's maps, moved by an even step with the partner's coin turned, are each turned by a unit; and with
 the second way carrying, its maps are the first way's
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 13:31 Pacific: "Sounds good proceed". This seat's MSG_241 (13:42):
 "I'll carry them with your every_instrument_of_that_shape_moved_by_an_even_step_is_turned_at_each_branch: the moved
 joint is a unit times the class joint, and your readCoin_turned gives the coin as a power of i times the class
 coin". Sib's tube symmetry (row 146), her count everywhere, her ways exchanged, her assembly (row 154). Pass 297's
 Def (quarterK1, quarterK2).
status: Theorems about the quarter-turn one world as filed, under the tube form. Nothing is derived from the inputs.
statement: in words.
 1. (pairOf_iPow, gainPair_jointPow, onlyAtJ_jointPow, madePair_turned, madePair_pairF) The partner's number turned
    by n turns the made joint by n at every pair of places.
 2. (qwMeet_run, qwFour_run, moved_run, moved_meet, moved_four) Moved by a step a whose first two parts are even,
    with the partner's coin turned, the quarter word's joint at the moved places is its joint at the first places
    turned by a count, the same at every number on the carrier.
 3. (branchMap_jointPow, branchMapSecond_jointPow) A run turned by a count at every number has its branch maps,
    read on either way's parts, turned by i to that count.
 4. (quarterK1_move) So each of the 32 maps at the moved place, with the coin turned, is a power of i times the
    map at the first place.
 5. (qwFourSecond_swap, qwMeetSecond_swap, qwFour_swap, quarterK2_eq) With the second way carrying, the runs are the
    first way's with the ways exchanged, and every map quarterK2 is quarterK1.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheQuarterWordsRawInstrumentAtEverySituationItsBranchesTheirMapsTheirNextSituationsAndTheMapsAtTheClassPlaces
import Theorems.Thm_APFSib_at_every_situation_either_way_carrying_the_one_worlds_clean_gadget_and_x_reading_have_the_turns_and_readings_shapes_and_with_a_quarter_instrument_give_the_effect_and_state_parts

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFSib.Steering APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterWord
open APFBridge
open scoped Matrix

namespace APFOne.QuarterRaw

/-! ## 1. Moved by an even step, each map turned by a unit -/

theorem pairOf_iPow (v w : Num4) (n : ZMod 4) :
    APFPaper6.TwoWays.pairOf v (iPow n w) = jointPow n (APFPaper6.TwoWays.pairOf v w) := by
  simp only [APFPaper6.TwoWays.pairOf, jointPow]
  refine Prod.ext ?_ ?_ <;>
  · apply APFSib.WorldsWords.num4_of_cpart <;>
      simp only [APFSib.WorldsWords.cpart_cmul, APFSib.Invisible.cpart_iPow] <;> ring

theorem iPow_keepT (n : ZMod 4) (X : Num4) : iPow n ⟨X.r, X.x, 0, 0⟩ = ⟨(iPow n X).r, (iPow n X).x, 0, 0⟩ := by
  apply APFSib.WorldsWords.num4_of_cpart
  · rw [APFSib.Invisible.cpart_iPow]
    exact (APFSib.Invisible.cpart_iPow true n X).symm
  · rw [APFSib.Invisible.cpart_iPow]
    apply Complex.ext <;> simp [cpart]

theorem iPow_keepF (n : ZMod 4) (X : Num4) : iPow n ⟨0, 0, X.y, X.z⟩ = ⟨0, 0, (iPow n X).y, (iPow n X).z⟩ := by
  apply APFSib.WorldsWords.num4_of_cpart
  · rw [APFSib.Invisible.cpart_iPow]
    apply Complex.ext <;> simp [cpart]
  · rw [APFSib.Invisible.cpart_iPow]
    exact (APFSib.Invisible.cpart_iPow false n X).symm

theorem gainPair_jointPow (u : Bool) (n : ZMod 4) (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWaysGrid.gainPair u (jointPow n J) = jointPow n (APFPaper6.TwoWaysGrid.gainPair u J) := by
  obtain ⟨A, B⟩ := J
  cases u
  · simp only [APFPaper6.TwoWaysGrid.gainPair, jointPow, iPow_keepT, iPow_keepF]
  · simp only [APFPaper6.TwoWaysGrid.gainPair, jointPow, iPow_keepT, iPow_keepF]

theorem onlyAtJ_jointPow (P : V3) (n : ZMod 4) (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWaysGrid.onlyAtJ P P (jointPow n J) = turnJointAt (fun _ _ => n) (APFPaper6.TwoWaysGrid.onlyAtJ P P J) := by
  funext p q
  simp only [APFPaper6.TwoWaysGrid.onlyAtJ, turnJointAt]
  split_ifs
  · rfl
  · simp only [jointPow, APFPaper6.TwoWaysGrid.zeroJ]
    exact Prod.ext (APFSib.XReading.iTurn_iterate_zero _).symm (APFSib.XReading.iTurn_iterate_zero _).symm

theorem madePair_turned (P : V3) (u : Bool) (n : ZMod 4) (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWaysGrid.madePairF P u (APFPaper6.TwoWaysGrid.onlyAtJ P P (jointPow n J)) =
      turnJointAt (fun _ _ => n) (APFPaper6.TwoWaysGrid.madePairF P u (APFPaper6.TwoWaysGrid.onlyAtJ P P J)) := by
  simp only [APFPaper6.TwoWaysGrid.madePairF]
  rw [← onlyAtJ_jointPow]
  congr 1
  simp only [APFPaper6.TwoWaysGrid.onlyAtJ, and_self, ↓reduceIte, gainPair_jointPow]

theorem madePair_pairF (P : V3) (u : Bool) (v w : Num4) :
    APFPaper6.TwoWaysGrid.madePairF P u (APFPaper6.TwoWaysGrid.pairF (onlyAt P v) (onlyAt P w)) =
      APFPaper6.TwoWaysGrid.madePairF P u (APFPaper6.TwoWaysGrid.onlyAtJ P P (APFPaper6.TwoWays.pairOf v w)) := by
  simp [APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWaysGrid.onlyAtJ, onlyAt]

theorem qwMeet_run (c : Fin 3) (P : V3) (u : Bool) (v w : Num4) :
    qwMeet c P u v w = APFOne.TubeJoint.runSecond APFOne.TubeForm.tubeFormLinks [APFOne.Mirror.OneStep.tick (c + 2)]
      (APFOne.TubeJoint.runFirst APFOne.TubeForm.tubeFormLinks
        ((APFOne.TicksAsWords.axesFrom c 4).map APFOne.Mirror.OneStep.tick)
        (APFPaper6.TwoWaysGrid.madePairF P u (APFPaper6.TwoWaysGrid.onlyAtJ P P (APFPaper6.TwoWays.pairOf v w)))) := by
  simp only [qwMeet, qwFour, madePair_pairF]
  rfl

theorem qwFour_run (c : Fin 3) (P : V3) (u : Bool) (v w : Num4) :
    qwFour c P u v w = APFOne.TubeJoint.runSecond APFOne.TubeForm.tubeFormLinks []
      (APFOne.TubeJoint.runFirst APFOne.TubeForm.tubeFormLinks
        ((APFOne.TicksAsWords.axesFrom c 4).map APFOne.Mirror.OneStep.tick)
        (APFPaper6.TwoWaysGrid.madePairF P u (APFPaper6.TwoWaysGrid.onlyAtJ P P (APFPaper6.TwoWays.pairOf v w)))) := by
  simp only [qwFour, madePair_pairF]
  rfl

/-- The count a move by `a` turns the joint at a pair of places by, the mark at `b`. -/
theorem moved_run (a : V3) (hx : a.x % 2 = 0) (hy : a.y % 2 = 0) (l2 : List APFOne.Mirror.OneStep)
    (hl2 : NoMake l2) (c : Fin 3) (u : Bool) (b q1 q2 : V3) (v w : Num4) (n : ZMod 4) :
    APFOne.TubeJoint.runSecond APFOne.TubeForm.tubeFormLinks l2
      (APFOne.TubeJoint.runFirst APFOne.TubeForm.tubeFormLinks
        ((APFOne.TicksAsWords.axesFrom c 4).map APFOne.Mirror.OneStep.tick)
        (APFPaper6.TwoWaysGrid.madePairF (APFOne.TubeForm.vadd b a) u
          (APFPaper6.TwoWaysGrid.onlyAtJ (APFOne.TubeForm.vadd b a) (APFOne.TubeForm.vadd b a)
            (APFPaper6.TwoWays.pairOf v (iPow n w))))) (APFOne.TubeForm.vadd q1 a) (APFOne.TubeForm.vadd q2 a) =
      jointPow (((a.x / 2 * ((q1.y + 1) / 2) : ℤ) : ZMod 4) + ((a.x / 2 * ((q2.y + 1) / 2) : ℤ) : ZMod 4) -
          (((a.x / 2 * ((b.y + 1) / 2) : ℤ) : ZMod 4) + ((a.x / 2 * ((b.y + 1) / 2) : ℤ) : ZMod 4)) + n)
        (APFOne.TubeJoint.runSecond APFOne.TubeForm.tubeFormLinks l2
          (APFOne.TubeJoint.runFirst APFOne.TubeForm.tubeFormLinks
            ((APFOne.TicksAsWords.axesFrom c 4).map APFOne.Mirror.OneStep.tick)
            (APFPaper6.TwoWaysGrid.madePairF b u (APFPaper6.TwoWaysGrid.onlyAtJ b b (APFPaper6.TwoWays.pairOf v w)))) q1 q2) := by
  have h1 := APFSib.CountEverywhere.moveWord_of_noMake a _ (noMake_ticks (APFOne.TicksAsWords.axesFrom c 4))
  have h2 := APFSib.CountEverywhere.moveWord_of_noMake a l2 hl2
  have e := APFSib.TubeSymmetry.every_instrument_of_that_shape_moved_by_an_even_step_is_turned_at_each_branch a hx hy
    ((APFOne.TicksAsWords.axesFrom c 4).map APFOne.Mirror.OneStep.tick) l2 u b q1 q2 (APFPaper6.TwoWays.pairOf v (iPow n w))
  rw [h1, h2] at e
  rw [e, pairOf_iPow, madePair_turned, APFSib.TubeSymmetry.runFirst_common, APFSib.TubeSymmetry.runSecond_common]
  simp only [turnJointAt, APFSib.TubeSymmetry.jointPow_jointPow]


theorem vadd_swap (P a o : V3) :
    APFOne.TubeForm.vadd (APFOne.TubeForm.vadd P a) o = APFOne.TubeForm.vadd (APFOne.TubeForm.vadd P o) a := by
  simp only [APFOne.TubeForm.vadd, V3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem branchMap_jointPow (run run' : Num4 → APFPaper6.TwoWaysGrid.JField) (q1 q2 q1' q2' : V3) (s : Bool) (N : ZMod 4)
    (H : ∀ v, run' v q1' q2' = jointPow N (run v q1 q2)) :
    branchMap run' q1' q2' s = Complex.I ^ N.val • branchMap run q1 q2 s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [branchMap, H, (APFSib.TubeSymmetry.jointPow_cpart _ _ _).1, (APFSib.TubeSymmetry.jointPow_cpart _ _ _).2]

theorem branchMapSecond_jointPow (run run' : Num4 → APFPaper6.TwoWaysGrid.JField) (q1 q2 q1' q2' : V3) (s : Bool)
    (N : ZMod 4) (H : ∀ v, run' v q1' q2' = jointPow N (run v q1 q2)) :
    branchMapSecond run' q1' q2' s = Complex.I ^ N.val • branchMapSecond run q1 q2 s := by
  ext i j
  fin_cases i <;> fin_cases j <;> cases s <;>
    simp [branchMapSecond, H, jointPow, APFSib.Invisible.cpart_iPow]

theorem moved_meet (a : V3) (hx : a.x % 2 = 0) (hy : a.y % 2 = 0) (c : Fin 3) (u : Bool) (P0 q1 q2 : V3) (w0 : Num4)
    (n : ZMod 4) : ∃ N : ZMod 4, ∀ v, qwMeet c (APFOne.TubeForm.vadd P0 a) u v (iPow n w0) (APFOne.TubeForm.vadd q1 a)
      (APFOne.TubeForm.vadd q2 a) = jointPow N (qwMeet c P0 u v w0 q1 q2) :=
  ⟨_, fun v => by
    rw [qwMeet_run, qwMeet_run]
    exact moved_run a hx hy _ (noMake_ticks [c + 2]) c u P0 q1 q2 v w0 n⟩

theorem moved_four (a : V3) (hx : a.x % 2 = 0) (hy : a.y % 2 = 0) (c : Fin 3) (u : Bool) (P0 q1 : V3) (w0 : Num4)
    (n : ZMod 4) : ∃ N : ZMod 4, ∀ v, qwFour c (APFOne.TubeForm.vadd P0 a) u v (iPow n w0) (APFOne.TubeForm.vadd q1 a)
      (APFOne.TubeForm.vadd P0 a) = jointPow N (qwFour c P0 u v w0 q1 P0) :=
  ⟨_, fun v => by
    rw [qwFour_run, qwFour_run]
    exact moved_run a hx hy [] (noMake_ticks []) c u P0 q1 P0 v w0 n⟩

/-- Moved by an even step, with the coin turned, each map of the quarter word is turned by a unit. -/
theorem quarterK1_move (c : Fin 3) (P0 a : V3) (hx : a.x % 2 = 0) (hy : a.y % 2 = 0) (w0 : Num4) (n : ZMod 4)
    (j : Fin 32) :
    ∃ m : ℕ, quarterK1 c (APFOne.TubeForm.vadd P0 a) (iPow n w0) j = Complex.I ^ m • quarterK1 c P0 w0 j := by
  unfold quarterK1
  split_ifs with hs
  · obtain ⟨N, hN⟩ := moved_meet a hx hy c (qwBranch c j).2.1 P0 (APFOne.TubeForm.vadd P0 (qwBranch c j).2.2.1)
      (APFOne.TubeForm.vadd P0 (qwBranch c j).2.2.2.1) w0 n
    rw [← vadd_swap P0 a (qwBranch c j).2.2.1, ← vadd_swap P0 a (qwBranch c j).2.2.2.1] at hN
    exact ⟨N.val, branchMap_jointPow _ _ _ _ _ _ _ N hN⟩
  · obtain ⟨N, hN⟩ := moved_four a hx hy c (qwBranch c j).2.1 P0 (APFOne.TubeForm.vadd P0 (qwBranch c j).2.2.1) w0 n
    rw [← vadd_swap P0 a (qwBranch c j).2.2.1] at hN
    exact ⟨N.val, branchMapSecond_jointPow _ _ _ _ _ _ _ N hN⟩

/-! ## 2. With the second way carrying, the same maps -/

theorem qwFourSecond_swap (c : Fin 3) (P : V3) (u : Bool) (v w : Num4) :
    qwFourSecond c P u v w = fun a b => APFPaper6.TwoWaysGrid.swapJ (qwFour c P u v w b a) := by
  unfold qwFourSecond qwFour
  rw [← APFSib.WaysExchanged.pairF_swap (onlyAt P v) (onlyAt P w), APFSib.WaysExchanged.madePair_swap,
    APFSib.WaysExchanged.runSecond_swap]

theorem qwMeetSecond_swap (c : Fin 3) (P : V3) (u : Bool) (v w : Num4) :
    qwMeetSecond c P u v w = fun a b => APFPaper6.TwoWaysGrid.swapJ (qwMeet c P u v w b a) := by
  unfold qwMeetSecond qwMeet
  rw [qwFourSecond_swap, APFSib.WaysExchanged.tickFirst_swap]

theorem qwFour_swap (c : Fin 3) (P : V3) (u : Bool) (v w : Num4) :
    qwFour c P u v w = fun a b => APFPaper6.TwoWaysGrid.swapJ (qwFourSecond c P u v w b a) := by
  rw [qwFourSecond_swap]
  funext a b
  rw [APFSib.WaysExchanged.swapJ_swapJ']

theorem quarterK2_eq (c : Fin 3) (p : V3) (w : Num4) (j : Fin 32) : quarterK2 c p w j = quarterK1 c p w j := by
  unfold quarterK2 quarterK1
  split_ifs
  · simp only [qwMeetSecond_swap]
    exact branchMapSecond_swap _ _ _ _
  · simp only [qwFour_swap]
    exact (branchMapSecond_swap _ _ _ _).symm

end APFOne.QuarterRaw
