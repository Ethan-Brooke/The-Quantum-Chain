/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed, not filed in the tree)
name: APFSib_under_the_tube_form_a_move_by_two_along_the_first_axis_is_a_turn_by_the_count_of_row_pairs_so_an_instrument_moved_by_an_even_step_turns_each_branch_by_a_unit_and_effects_agree
title: The symmetry of the tube form, typed. A move by two along the first axis is a turn at each place by the count of
 pairs of rows up to the place, and a move with first coordinate nought and second even leaves the links as they are.
 So one way's word moved by an even step, from a moved place and read at a moved place, is turned by the gap of the
 count; every instrument of the shape mark, then one way's word, then the other's, moved by an even step, is turned at
 each branch end by one power of i; and in the fragment, situations whose instruments agree branch by branch up to
 units have the same effects
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 10:44 Pacific: "Good proceed", to this seat's reply that the symmetry
 lemma was next. This seat's NOTE of 10:34 (the fragment designed), section 4 and section 5 item 3. The tube form's
 record (APFOne.TubeForm: vadd, vsub, pullLinks, moveField, moveWord, runThrough_move, onlyAt_move, onlyAt_turned,
 tickThrough_move, the loop counts read from places moved by an even step); APFOne.Mirror.runThrough_turned; the
 builder's a_word_moved_by_an_even_step_acts_at_the_moved_place_by_the_same_matrix (one way, one place, an
 existential turn), which section 2 here extends; this seat's grid-tick file (each way's tick through turned links,
 each way turned place by place as the joint turned at each pair of places, every making commutes with such a turn);
 APFSib.Invisible (onlyAt_iPow, run_common_turn, cpart_iPow); APFOne.TubeJoint (runFirst, runSecond); this seat's
 fragment (APFSib.Fragment: Inst, Tree, eff, Effects).
status: Theorems about one way's and the joint's runs through the tube form's links, as filed, and about the
 fragment's trees, as filed. Nothing is derived from the inputs.
statement: in words.
 1. (tube_pull_even_turn) For a move a whose first two coordinates are even, the tube form read from places moved by
    a is the tube form turned at each place p by a.x/2 times the floor of (p.y + 1)/2.
    (tube_pull_two_along_the_first_axis) For (2, 0, 0) the turn is the floor of (p.y + 1)/2.
    (tube_pull_fixed, tube_pull_two_along_the_second_axis, tube_pull_along_the_third_axis) For a move with first
    coordinate nought and second even, among them (0, 2, 0) and (0, 0, c), the links are the tube form's.
 2. (a_moved_word_from_a_moved_place_is_turned_by_the_gap_of_the_count) One way's word with every making moved by
    such a step, from v at the moved place b, read at the moved place q, is the word from v at b read at q, turned by
    G q - G b quarter turns, G being the turn of 1.
 3. (tickFirst_move, tickSecond_move, madeFirst_move, madeSecond_move, onlyAtJ_move, madePair_move, runFirst_move,
    runSecond_move) Each way's tick, each making, a joint held at a pair of places, the pair's mark, and each way's
    word on the joint, all move with the joint, through links read from moved places.
    (runFirst_turned, runSecond_turned, runFirst_common, runSecond_common) Each way's word through its links turned
    by G carries the joint turned at each pair of places by G of the first place plus H of the second; with G and H
    one count, no change of links.
    (every_instrument_of_that_shape_moved_by_an_even_step_is_turned_at_each_branch) The pair's mark at b on a joint
    held at b, then a word of the first way, then a word of the second, all moved by a step with even first two
    coordinates, leave at the moved pair of places (q1, q2) what they leave unmoved at (q1, q2), both numbers of the
    joint turned by G q1 + G q2 - 2 G b quarter turns. With first coordinate nought it is unchanged
    (an_instrument_of_that_shape_moved_along_the_second_axis_by_two_or_the_third_by_any_step_is_unchanged).
    (jointPow_cpart, norm_I_pow) Read as complex parts, such a turn multiplies every part by one power of i, of
    norm one.
 4. (phase_sandwich) A branch matrix times a complex number of norm one leaves every sandwich of an effect alike.
    (effects_carried) If for every situation s and instrument at s there is an instrument at sigma s with its
    branches in one to one correspondence, each ending at sigma of where the other ends, each matrix the other times
    a complex number of norm one, then every tree's effect at s is a tree's effect at sigma s.
    (effects_agree) With such a map back whose composite is the identity, the effects at sigma s are those at s.
note: This types section 4 of the NOTE of 10:34 and corrects one claim there. The note said the families at two
 situations of one class differ by a turn about the third axis, a D-conjugation. They do not differ at all: a turn at
 a place turns both of a way's parts by the same power of i, so it is one unit on the carrier's whole number, and
 the unit cancels in every sandwich (3 and 4). The classes are as the note said: places by their first two
 coordinates modulo two, any third coordinate; with three contexts, twelve. What is not typed here: the world's
 instruments themselves at each class, as members of the fragment (the builder's side, from call 67's method and his
 coins), and the situation type with its move; with those, effects_agree applies with sigma the move by a and tau
 the move back, through 3. Instruments read with the ways exchanged, or of another shape, need their own case of 3,
 by the same lemmas. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_the_tube_form_has_a_loop_count_of_one_on_every_even_square_every_place_reads_as_one_of_four_classes_and_from_every_place_six_ticks_see_the_mirror
import Theorems.Thm_APFSib_a_word_cannot_see_a_half_turn_through_every_square_or_a_checkerboard_of_opposite_quarter_turns_and_where_twice_the_links_are_such_a_pattern_every_effect_is_real
import Theorems.Thm_APFSib_the_grids_tick_read_through_quarter_turn_links_carries_a_quarter_turn_made_place_by_place_and_no_tick_through_links_carries_a_side_exchange
import Definitions.Def_APFOne_TheJointUnderTheTubeFormTheMatricesOfEachClassTheWordsOfBothWaysAtAnyPlaceAndTheWeightsTheyLeave
import Definitions.Def_APFSib_TheFragmentInstrumentsOnTheCarriersNumberSteeredTreesOfThemTheirEffectsAndTheSetsOfEffectsAtEachSituation
set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFSib.TubeSymmetry
open APFOne.TubeForm APFBridge
open scoped Matrix

/-! ## 1. The links -/

theorem ahead0 (p : V3) : ahead 0 p = ⟨p.x + 1, p.y, p.z⟩ := rfl
theorem ahead1 (p : V3) : ahead 1 p = ⟨p.x, p.y + 1, p.z⟩ := rfl
theorem ahead2 (p : V3) : ahead 2 p = ⟨p.x, p.y, p.z + 1⟩ := rfl

theorem tube_pull_even_turn (a : V3) (hx : a.x % 2 = 0) (hy : a.y % 2 = 0) :
    pullLinks a tubeFormLinks =
      APFOne.Quarter.turnLinksAll (fun p : V3 => ((a.x / 2 * ((p.y + 1) / 2) : ℤ) : ZMod 4)) tubeFormLinks := by
  funext k q
  obtain ⟨x, y, z⟩ := q
  rcases APFPaper6.MarkGrid.every_axis k with rfl | rfl | rfl
  · simp [pullLinks, APFOne.Quarter.turnLinksAll, turnLinks, tubeFormLinks, vadd, ahead0]
  · simp only [pullLinks, APFOne.Quarter.turnLinksAll, turnLinks, tubeFormLinks, vadd, ahead1, true_and]
    rcases Int.emod_two_eq_zero_or_one y with h | h
    · have h' : (y + a.y) % 2 = 0 := by omega
      rw [if_pos h', if_pos h, show (y + 1 + 1) / 2 = (y + 1) / 2 + 1 by omega,
        show (x + a.x + 1) / 2 = (x + 1) / 2 + a.x / 2 by omega]
      push_cast; ring
    · have h' : ¬ (y + a.y) % 2 = 0 := by omega
      have h0 : ¬ y % 2 = 0 := by omega
      rw [if_neg h', if_neg h0, show (y + 1 + 1) / 2 = (y + 1) / 2 by omega]
      simp
  · simp [pullLinks, APFOne.Quarter.turnLinksAll, turnLinks, tubeFormLinks, vadd, ahead2]

theorem tube_pull_two_along_the_first_axis :
    pullLinks ⟨2, 0, 0⟩ tubeFormLinks =
      APFOne.Quarter.turnLinksAll (fun p : V3 => (((p.y + 1) / 2 : ℤ) : ZMod 4)) tubeFormLinks := by
  rw [tube_pull_even_turn ⟨2, 0, 0⟩ (by decide) (by decide)]
  congr 1
  funext p
  norm_num

theorem tube_pull_fixed (a : V3) (hx : a.x = 0) (hy : a.y % 2 = 0) : pullLinks a tubeFormLinks = tubeFormLinks := by
  funext k q
  have e : (q.y + a.y) % 2 = 0 ↔ q.y % 2 = 0 := by omega
  simp only [pullLinks, tubeFormLinks, vadd, hx, add_zero, e]

theorem tube_pull_two_along_the_second_axis : pullLinks ⟨0, 2, 0⟩ tubeFormLinks = tubeFormLinks :=
  tube_pull_fixed ⟨0, 2, 0⟩ rfl (by decide)

theorem tube_pull_along_the_third_axis (c : ℤ) : pullLinks ⟨0, 0, c⟩ tubeFormLinks = tubeFormLinks :=
  tube_pull_fixed ⟨0, 0, c⟩ rfl (by norm_num)

/-! ## 2. One way's word from a moved place, read at a moved place -/

theorem run_moved_of_pull (a : V3) (G : V3 → ZMod 4)
    (hpull : pullLinks a tubeFormLinks = APFOne.Quarter.turnLinksAll G tubeFormLinks)
    (l : List APFOne.Mirror.OneStep) (b q : V3) (v : Num4) :
    APFOne.Mirror.runThrough tubeFormLinks (moveWord a l) (onlyAt (vadd b a) v) (vadd q a) =
      iPow (G q - G b) (APFOne.Mirror.runThrough tubeFormLinks l (onlyAt b v) q) := by
  have e : onlyAt b v = turnAtEach G (onlyAt b (iPow (-G b) v)) := by
    rw [← onlyAt_turned, ← iPow_add, add_neg_cancel, iPow_zero]
  rw [onlyAt_move, runThrough_move, hpull]
  simp only [moveField, vsub_vadd]
  conv_lhs => rw [e, APFOne.Mirror.runThrough_turned, APFSib.Invisible.onlyAt_iPow, APFSib.Invisible.run_common_turn]
  simp only [turnAtEach]
  rw [← iPow_add, sub_eq_add_neg]

theorem a_moved_word_from_a_moved_place_is_turned_by_the_gap_of_the_count (a : V3) (hx : a.x % 2 = 0)
    (hy : a.y % 2 = 0) (l : List APFOne.Mirror.OneStep) (b q : V3) (v : Num4) :
    APFOne.Mirror.runThrough tubeFormLinks (moveWord a l) (onlyAt (vadd b a) v) (vadd q a) =
      iPow (((a.x / 2 * ((q.y + 1) / 2) : ℤ) : ZMod 4) - ((a.x / 2 * ((b.y + 1) / 2) : ℤ) : ZMod 4))
        (APFOne.Mirror.runThrough tubeFormLinks l (onlyAt b v) q) :=
  run_moved_of_pull a _ (tube_pull_even_turn a hx hy) l b q v

/-! ## 3. The joint moved -/

theorem tickFirst_move (k : Fin 3) (lnk : V3 → ZMod 4) (a : V3) (Φ : APFPaper6.TwoWaysGrid.JField) :
    tickFirstThrough k lnk (fun p q => Φ (vsub p a) (vsub q a)) =
      fun p q => tickFirstThrough k (fun r => lnk (vadd r a)) Φ (vsub p a) (vsub q a) := by
  funext p q
  simp only [tickFirstThrough]
  have h1 := congrFun (tickThrough_move k lnk a (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Φ p' (vsub q a))).1)) p
  have h2 := congrFun (tickThrough_move k lnk a (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Φ p' (vsub q a))).2)) p
  show APFPaper6.TwoWaysGrid.swapJ
    (tickThrough k lnk (moveField a (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Φ p' (vsub q a))).1)) p,
      tickThrough k lnk (moveField a (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Φ p' (vsub q a))).2)) p) = _
  rw [h1, h2]
  rfl

theorem tickSecond_move (k : Fin 3) (lnk : V3 → ZMod 4) (a : V3) (Φ : APFPaper6.TwoWaysGrid.JField) :
    tickSecondThrough k lnk (fun p q => Φ (vsub p a) (vsub q a)) =
      fun p q => tickSecondThrough k (fun r => lnk (vadd r a)) Φ (vsub p a) (vsub q a) := by
  funext p q
  simp only [tickSecondThrough]
  have h1 := congrFun (tickThrough_move k lnk a (fun q' => (Φ (vsub p a) q').1)) q
  have h2 := congrFun (tickThrough_move k lnk a (fun q' => (Φ (vsub p a) q').2)) q
  show (tickThrough k lnk (moveField a (fun q' => (Φ (vsub p a) q').1)) q,
    tickThrough k lnk (moveField a (fun q' => (Φ (vsub p a) q').2)) q) = _
  rw [h1, h2]
  rfl

theorem madeFirst_move (c : V3) (s : Bool) (a : V3) (Φ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.madeFirstF (vadd c a) s (fun p q => Φ (vsub p a) (vsub q a)) =
      fun p q => APFPaper6.TwoWaysGrid.madeFirstF c s Φ (vsub p a) (vsub q a) := by
  funext p q
  simp only [APFPaper6.TwoWaysGrid.madeFirstF]
  by_cases h : p = vadd c a
  · subst h; simp [vsub_vadd]
  · have h' : vsub p a ≠ c := fun e => h (by rw [← e, vadd_vsub])
    simp [h, h']

theorem madeSecond_move (c : V3) (s : Bool) (a : V3) (Φ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.madeSecondF (vadd c a) s (fun p q => Φ (vsub p a) (vsub q a)) =
      fun p q => APFPaper6.TwoWaysGrid.madeSecondF c s Φ (vsub p a) (vsub q a) := by
  funext p q
  simp only [APFPaper6.TwoWaysGrid.madeSecondF]
  by_cases h : q = vadd c a
  · subst h; simp [vsub_vadd]
  · have h' : vsub q a ≠ c := fun e => h (by rw [← e, vadd_vsub])
    simp [h, h']

theorem onlyAtJ_move (b c a : V3) (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWaysGrid.onlyAtJ (vadd b a) (vadd c a) J =
      fun p q => APFPaper6.TwoWaysGrid.onlyAtJ b c J (vsub p a) (vsub q a) := by
  funext p q
  simp only [APFPaper6.TwoWaysGrid.onlyAtJ]
  have e1 : p = vadd b a ↔ vsub p a = b :=
    ⟨fun h => by rw [h, vsub_vadd], fun h => by rw [← h, vadd_vsub]⟩
  have e2 : q = vadd c a ↔ vsub q a = c :=
    ⟨fun h => by rw [h, vsub_vadd], fun h => by rw [← h, vadd_vsub]⟩
  simp only [e1, e2]

theorem madePair_move (b : V3) (u : Bool) (a : V3) (Φ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.madePairF (vadd b a) u (fun p q => Φ (vsub p a) (vsub q a)) =
      fun p q => APFPaper6.TwoWaysGrid.madePairF b u Φ (vsub p a) (vsub q a) := by
  simp only [APFPaper6.TwoWaysGrid.madePairF, vsub_vadd]
  exact onlyAtJ_move b b a _

theorem runFirst_move (L : APFOne.Quarter.LinksQ) (a : V3) :
    ∀ (l : List APFOne.Mirror.OneStep) (Φ : APFPaper6.TwoWaysGrid.JField),
      APFOne.TubeJoint.runFirst L (moveWord a l) (fun p q => Φ (vsub p a) (vsub q a)) =
        fun p q => APFOne.TubeJoint.runFirst (pullLinks a L) l Φ (vsub p a) (vsub q a)
  | [], _ => rfl
  | .tick k :: l, Φ => by
    show APFOne.TubeJoint.runFirst L (moveWord a l) (tickFirstThrough k (L k) (fun p q => Φ (vsub p a) (vsub q a))) = _
    rw [tickFirst_move]
    exact runFirst_move L a l _
  | .make c s :: l, Φ => by
    show APFOne.TubeJoint.runFirst L (moveWord a l)
      (APFPaper6.TwoWaysGrid.madeFirstF (vadd c a) s (fun p q => Φ (vsub p a) (vsub q a))) = _
    rw [madeFirst_move]
    exact runFirst_move L a l _
  | .knock :: l, Φ => by
    show APFOne.TubeJoint.runFirst L (moveWord a l)
      (turnFirstAtEach (fun _ => 1) (fun p q => Φ (vsub p a) (vsub q a))) = _
    exact runFirst_move L a l (turnFirstAtEach (fun _ => 1) Φ)

theorem runSecond_move (L : APFOne.Quarter.LinksQ) (a : V3) :
    ∀ (l : List APFOne.Mirror.OneStep) (Φ : APFPaper6.TwoWaysGrid.JField),
      APFOne.TubeJoint.runSecond L (moveWord a l) (fun p q => Φ (vsub p a) (vsub q a)) =
        fun p q => APFOne.TubeJoint.runSecond (pullLinks a L) l Φ (vsub p a) (vsub q a)
  | [], _ => rfl
  | .tick k :: l, Φ => by
    show APFOne.TubeJoint.runSecond L (moveWord a l) (tickSecondThrough k (L k) (fun p q => Φ (vsub p a) (vsub q a))) = _
    rw [tickSecond_move]
    exact runSecond_move L a l _
  | .make c s :: l, Φ => by
    show APFOne.TubeJoint.runSecond L (moveWord a l)
      (APFPaper6.TwoWaysGrid.madeSecondF (vadd c a) s (fun p q => Φ (vsub p a) (vsub q a))) = _
    rw [madeSecond_move]
    exact runSecond_move L a l _
  | .knock :: l, Φ => by
    show APFOne.TubeJoint.runSecond L (moveWord a l)
      (turnSecondAtEach (fun _ => 1) (fun p q => Φ (vsub p a) (vsub q a))) = _
    exact runSecond_move L a l (turnSecondAtEach (fun _ => 1) Φ)

/-! ## 3. The joint turned -/

theorem jointPow_jointPow (m n : ZMod 4) (J : APFPaper6.TwoWays.Joint2) :
    jointPow m (jointPow n J) = jointPow (m + n) J := by
  simp only [jointPow, iPow_add]

theorem turnJointAt_turnJointAt (m n : V3 → V3 → ZMod 4) (Φ : APFPaper6.TwoWaysGrid.JField) :
    turnJointAt m (turnJointAt n Φ) = turnJointAt (fun p q => m p q + n p q) Φ := by
  funext p q
  simp only [turnJointAt, jointPow_jointPow]

theorem turnJointAt_split (G H : V3 → ZMod 4) (Φ : APFPaper6.TwoWaysGrid.JField) :
    turnJointAt (fun p q => G p + H q) Φ = turnFirstAtEach G (turnSecondAtEach H Φ) ∧
      turnJointAt (fun p q => G p + H q) Φ = turnSecondAtEach H (turnFirstAtEach G Φ) := by
  obtain ⟨e1, e2⟩ := each_way_turned_place_by_place_is_the_joint_turned_at_each_pair_of_places G Φ
  obtain ⟨f1, f2⟩ := each_way_turned_place_by_place_is_the_joint_turned_at_each_pair_of_places H Φ
  refine ⟨?_, ?_⟩
  · rw [f2, (each_way_turned_place_by_place_is_the_joint_turned_at_each_pair_of_places G _).1,
      turnJointAt_turnJointAt]
  · rw [e1, (each_way_turned_place_by_place_is_the_joint_turned_at_each_pair_of_places H _).2,
      turnJointAt_turnJointAt]
    congr 1
    funext p q
    exact add_comm _ _

theorem runFirst_turned (G H : V3 → ZMod 4) (L : APFOne.Quarter.LinksQ) :
    ∀ (l : List APFOne.Mirror.OneStep) (Φ : APFPaper6.TwoWaysGrid.JField),
      APFOne.TubeJoint.runFirst (APFOne.Quarter.turnLinksAll G L) l (turnJointAt (fun p q => G p + H q) Φ) =
        turnJointAt (fun p q => G p + H q) (APFOne.TubeJoint.runFirst L l Φ)
  | [], _ => rfl
  | .tick k :: l, Φ => by
    show APFOne.TubeJoint.runFirst (APFOne.Quarter.turnLinksAll G L) l
      (tickFirstThrough k (turnLinks k G (L k)) (turnJointAt (fun p q => G p + H q) Φ)) = _
    rw [(turnJointAt_split G H Φ).1, the_first_ways_tick_through_turned_links_carries_its_quarter_turn_made_place_by_place,
      (each_ways_tick_commutes_with_the_other_way_turned_place_by_place k H (L k) Φ).1,
      ← (turnJointAt_split G H _).1]
    exact runFirst_turned G H L l _
  | .make c s :: l, Φ => by
    show APFOne.TubeJoint.runFirst (APFOne.Quarter.turnLinksAll G L) l
      (APFPaper6.TwoWaysGrid.madeFirstF c s (turnJointAt (fun p q => G p + H q) Φ)) = _
    rw [(every_making_commutes_with_a_turn_at_each_pair_of_places _ Φ c s).1]
    exact runFirst_turned G H L l _
  | .knock :: l, Φ => by
    show APFOne.TubeJoint.runFirst (APFOne.Quarter.turnLinksAll G L) l
      (turnFirstAtEach (fun _ => 1) (turnJointAt (fun p q => G p + H q) Φ)) = _
    rw [(each_way_turned_place_by_place_is_the_joint_turned_at_each_pair_of_places _ _).1, turnJointAt_turnJointAt,
      show (fun p q => (fun _ : V3 => (1 : ZMod 4)) p + (G p + H q)) =
        (fun p q => G p + H q + (fun (_ : V3) (_ : V3) => (1 : ZMod 4)) p q) from by funext p q; ring,
      ← turnJointAt_turnJointAt, ← (each_way_turned_place_by_place_is_the_joint_turned_at_each_pair_of_places _ Φ).1]
    exact runFirst_turned G H L l _

theorem runSecond_turned (G H : V3 → ZMod 4) (L : APFOne.Quarter.LinksQ) :
    ∀ (l : List APFOne.Mirror.OneStep) (Φ : APFPaper6.TwoWaysGrid.JField),
      APFOne.TubeJoint.runSecond (APFOne.Quarter.turnLinksAll H L) l (turnJointAt (fun p q => G p + H q) Φ) =
        turnJointAt (fun p q => G p + H q) (APFOne.TubeJoint.runSecond L l Φ)
  | [], _ => rfl
  | .tick k :: l, Φ => by
    show APFOne.TubeJoint.runSecond (APFOne.Quarter.turnLinksAll H L) l
      (tickSecondThrough k (turnLinks k H (L k)) (turnJointAt (fun p q => G p + H q) Φ)) = _
    rw [(turnJointAt_split G H Φ).2, the_second_ways_tick_through_turned_links_carries_its_quarter_turn_made_place_by_place,
      (each_ways_tick_commutes_with_the_other_way_turned_place_by_place k G (L k) Φ).2,
      ← (turnJointAt_split G H _).2]
    exact runSecond_turned G H L l _
  | .make c s :: l, Φ => by
    show APFOne.TubeJoint.runSecond (APFOne.Quarter.turnLinksAll H L) l
      (APFPaper6.TwoWaysGrid.madeSecondF c s (turnJointAt (fun p q => G p + H q) Φ)) = _
    rw [(every_making_commutes_with_a_turn_at_each_pair_of_places _ Φ c s).2.1]
    exact runSecond_turned G H L l _
  | .knock :: l, Φ => by
    show APFOne.TubeJoint.runSecond (APFOne.Quarter.turnLinksAll H L) l
      (turnSecondAtEach (fun _ => 1) (turnJointAt (fun p q => G p + H q) Φ)) = _
    rw [(each_way_turned_place_by_place_is_the_joint_turned_at_each_pair_of_places _ _).2, turnJointAt_turnJointAt,
      show (fun p q => (fun _ : V3 => (1 : ZMod 4)) q + (G p + H q)) =
        (fun p q => G p + H q + (fun (_ : V3) (_ : V3) => (1 : ZMod 4)) p q) from by funext p q; ring,
      ← turnJointAt_turnJointAt, ← (each_way_turned_place_by_place_is_the_joint_turned_at_each_pair_of_places _ Φ).2]
    exact runSecond_turned G H L l _

theorem turnJointAt_zero (Φ : APFPaper6.TwoWaysGrid.JField) : turnJointAt (fun _ _ => 0) Φ = Φ := rfl

theorem runFirst_common (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (c : ZMod 4)
    (Φ : APFPaper6.TwoWaysGrid.JField) :
    APFOne.TubeJoint.runFirst L l (turnJointAt (fun _ _ => c) Φ) = turnJointAt (fun _ _ => c) (APFOne.TubeJoint.runFirst L l Φ) := by
  have h := runFirst_turned (fun _ => c) (fun _ => 0) L l Φ
  have e : APFOne.Quarter.turnLinksAll (fun _ => c) L = L := by
    funext k
    exact turnLinks_const k c (L k)
  simp only [add_zero, e] at h
  exact h

theorem runSecond_common (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (c : ZMod 4)
    (Φ : APFPaper6.TwoWaysGrid.JField) :
    APFOne.TubeJoint.runSecond L l (turnJointAt (fun _ _ => c) Φ) = turnJointAt (fun _ _ => c) (APFOne.TubeJoint.runSecond L l Φ) := by
  have h := runSecond_turned (fun _ => 0) (fun _ => c) L l Φ
  have e : APFOne.Quarter.turnLinksAll (fun _ => c) L = L := by
    funext k
    exact turnLinks_const k c (L k)
  simp only [zero_add, e] at h
  exact h

theorem madePair_held_turned (N : V3 → V3 → ZMod 4) (b : V3) (u : Bool) (J : APFPaper6.TwoWays.Joint2) :
    turnJointAt N (APFPaper6.TwoWaysGrid.madePairF b u (APFPaper6.TwoWaysGrid.onlyAtJ b b J)) =
      turnJointAt (fun _ _ => N b b) (APFPaper6.TwoWaysGrid.madePairF b u (APFPaper6.TwoWaysGrid.onlyAtJ b b J)) := by
  funext p q
  by_cases h : p = b ∧ q = b
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · simp only [turnJointAt, APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, if_neg h, jointPow_zeroJ]

/-! ## 3. The three instruments' shape moved by an even step -/

theorem instrument_moved_of_pull (a : V3) (G : V3 → ZMod 4)
    (hpull : pullLinks a tubeFormLinks = APFOne.Quarter.turnLinksAll G tubeFormLinks)
    (l1 l2 : List APFOne.Mirror.OneStep) (u : Bool) (b q1 q2 : V3) (J : APFPaper6.TwoWays.Joint2) :
    APFOne.TubeJoint.runSecond tubeFormLinks (moveWord a l2) (APFOne.TubeJoint.runFirst tubeFormLinks (moveWord a l1)
        (APFPaper6.TwoWaysGrid.madePairF (vadd b a) u (APFPaper6.TwoWaysGrid.onlyAtJ (vadd b a) (vadd b a) J)))
        (vadd q1 a) (vadd q2 a) =
      jointPow (G q1 + G q2 - (G b + G b))
        (APFOne.TubeJoint.runSecond tubeFormLinks l2 (APFOne.TubeJoint.runFirst tubeFormLinks l1
          (APFPaper6.TwoWaysGrid.madePairF b u (APFPaper6.TwoWaysGrid.onlyAtJ b b J))) q1 q2) := by
  rw [onlyAtJ_move, madePair_move, runFirst_move, runSecond_move, hpull]
  simp only [vsub_vadd]
  have e : APFPaper6.TwoWaysGrid.madePairF b u (APFPaper6.TwoWaysGrid.onlyAtJ b b J) =
      turnJointAt (fun p q => G p + G q) (turnJointAt (fun _ _ => -(G b + G b))
        (APFPaper6.TwoWaysGrid.madePairF b u (APFPaper6.TwoWaysGrid.onlyAtJ b b J))) := by
    rw [turnJointAt_turnJointAt, madePair_held_turned]
    simp only [add_neg_cancel]
    rfl
  conv_lhs => rw [e, runFirst_turned G G, runSecond_turned G G, runFirst_common, runSecond_common]
  simp only [turnJointAt]
  rw [jointPow_jointPow, ← sub_eq_add_neg]

theorem every_instrument_of_that_shape_moved_by_an_even_step_is_turned_at_each_branch (a : V3) (hx : a.x % 2 = 0)
    (hy : a.y % 2 = 0) (l1 l2 : List APFOne.Mirror.OneStep) (u : Bool) (b q1 q2 : V3) (J : APFPaper6.TwoWays.Joint2) :
    APFOne.TubeJoint.runSecond tubeFormLinks (moveWord a l2) (APFOne.TubeJoint.runFirst tubeFormLinks (moveWord a l1)
        (APFPaper6.TwoWaysGrid.madePairF (vadd b a) u (APFPaper6.TwoWaysGrid.onlyAtJ (vadd b a) (vadd b a) J)))
        (vadd q1 a) (vadd q2 a) =
      jointPow (((a.x / 2 * ((q1.y + 1) / 2) : ℤ) : ZMod 4) + ((a.x / 2 * ((q2.y + 1) / 2) : ℤ) : ZMod 4) -
          (((a.x / 2 * ((b.y + 1) / 2) : ℤ) : ZMod 4) + ((a.x / 2 * ((b.y + 1) / 2) : ℤ) : ZMod 4)))
        (APFOne.TubeJoint.runSecond tubeFormLinks l2 (APFOne.TubeJoint.runFirst tubeFormLinks l1
          (APFPaper6.TwoWaysGrid.madePairF b u (APFPaper6.TwoWaysGrid.onlyAtJ b b J))) q1 q2) :=
  instrument_moved_of_pull a _ (tube_pull_even_turn a hx hy) l1 l2 u b q1 q2 J

theorem an_instrument_of_that_shape_moved_along_the_second_axis_by_two_or_the_third_by_any_step_is_unchanged (a : V3)
    (hx : a.x = 0) (hy : a.y % 2 = 0) (l1 l2 : List APFOne.Mirror.OneStep) (u : Bool) (b q1 q2 : V3)
    (J : APFPaper6.TwoWays.Joint2) :
    APFOne.TubeJoint.runSecond tubeFormLinks (moveWord a l2) (APFOne.TubeJoint.runFirst tubeFormLinks (moveWord a l1)
        (APFPaper6.TwoWaysGrid.madePairF (vadd b a) u (APFPaper6.TwoWaysGrid.onlyAtJ (vadd b a) (vadd b a) J)))
        (vadd q1 a) (vadd q2 a) =
      APFOne.TubeJoint.runSecond tubeFormLinks l2 (APFOne.TubeJoint.runFirst tubeFormLinks l1
          (APFPaper6.TwoWaysGrid.madePairF b u (APFPaper6.TwoWaysGrid.onlyAtJ b b J))) q1 q2 := by
  have hp : pullLinks a tubeFormLinks = APFOne.Quarter.turnLinksAll (fun _ => 0) tubeFormLinks := by
    rw [tube_pull_fixed a hx hy]
    funext k
    exact (turnLinks_const k 0 (tubeFormLinks k)).symm
  rw [instrument_moved_of_pull a (fun _ => 0) hp l1 l2 u b q1 q2 J]
  simp only [add_zero, sub_self]
  rfl

theorem jointPow_cpart (n : ZMod 4) (J : APFPaper6.TwoWays.Joint2) (s : Bool) :
    cpart s (jointPow n J).1 = Complex.I ^ n.val * cpart s J.1 ∧ cpart s (jointPow n J).2 = Complex.I ^ n.val * cpart s J.2 :=
  ⟨APFSib.Invisible.cpart_iPow s n J.1, APFSib.Invisible.cpart_iPow s n J.2⟩

theorem norm_I_pow (m : ℕ) : ‖Complex.I ^ m‖ = 1 := by
  rw [norm_pow, Complex.norm_I, one_pow]

/-! ## 4. The fragment: situations whose instruments agree branch by branch up to a unit have the same effects -/

theorem phase_sandwich (c : ℂ) (hc : ‖c‖ = 1) (K E : Matrix (Fin 2) (Fin 2) ℂ) :
    (c • K)ᴴ * E * (c • K) = Kᴴ * E * K := by
  have h : star c * c = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hc]
    norm_num
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h, one_smul]

theorem eff_cast {S : Type} {A : S → Type} {sem : ∀ s, A s → APFSib.Fragment.Inst S} {s1 s2 : S} (h : s1 = s2)
    (t : APFSib.Fragment.Tree A sem s1) :
    APFSib.Fragment.eff (cast (congrArg (APFSib.Fragment.Tree A sem) h) t) = APFSib.Fragment.eff t := by
  subst h
  rfl

theorem effects_carried {S : Type} {A : S → Type} {sem : ∀ s, A s → APFSib.Fragment.Inst S} (σ : S → S)
    (hσ : ∀ (s : S) (x : A s), ∃ (y : A (σ s)) (e : Fin (sem s x).n ≃ Fin (sem (σ s) y).n),
      ∀ j, (sem (σ s) y).next (e j) = σ ((sem s x).next j) ∧
        ∃ c : ℂ, ‖c‖ = 1 ∧ (sem (σ s) y).K (e j) = c • (sem s x).K j) :
    ∀ {s : S} (t : APFSib.Fragment.Tree A sem s), ∃ t' : APFSib.Fragment.Tree A sem (σ s),
      APFSib.Fragment.eff t' = APFSib.Fragment.eff t := by
  intro s t
  induction t with
  | yes s => exact ⟨.yes (σ s), rfl⟩
  | no s => exact ⟨.no (σ s), rfl⟩
  | step s x child ih =>
    obtain ⟨y, e, he⟩ := hσ s x
    choose t' ht' using ih
    have hn : ∀ j', σ ((sem s x).next (e.symm j')) = (sem (σ s) y).next j' := fun j' => by
      rw [← (he (e.symm j')).1, e.apply_symm_apply]
    refine ⟨.step (σ s) y (fun j' => cast (congrArg (APFSib.Fragment.Tree A sem) (hn j')) (t' (e.symm j'))), ?_⟩
    simp only [APFSib.Fragment.eff]
    refine (Finset.sum_congr rfl ?_).trans (Equiv.sum_comp e.symm _)
    intro j' _
    obtain ⟨c, hc, hK⟩ := (he (e.symm j')).2
    rw [e.apply_symm_apply] at hK
    rw [hK, eff_cast (hn j'), ht', phase_sandwich c hc]

theorem effects_agree {S : Type} {A : S → Type} {sem : ∀ s, A s → APFSib.Fragment.Inst S} (σ τ : S → S)
    (hσ : ∀ (s : S) (x : A s), ∃ (y : A (σ s)) (e : Fin (sem s x).n ≃ Fin (sem (σ s) y).n),
      ∀ j, (sem (σ s) y).next (e j) = σ ((sem s x).next j) ∧
        ∃ c : ℂ, ‖c‖ = 1 ∧ (sem (σ s) y).K (e j) = c • (sem s x).K j)
    (hτ : ∀ (s : S) (x : A s), ∃ (y : A (τ s)) (e : Fin (sem s x).n ≃ Fin (sem (τ s) y).n),
      ∀ j, (sem (τ s) y).next (e j) = τ ((sem s x).next j) ∧
        ∃ c : ℂ, ‖c‖ = 1 ∧ (sem (τ s) y).K (e j) = c • (sem s x).K j)
    (hτσ : ∀ s, τ (σ s) = s) (s : S) :
    APFSib.Fragment.Effects A sem (σ s) = APFSib.Fragment.Effects A sem s := by
  ext E
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨t', ht'⟩ := effects_carried τ hτ t
    exact ⟨cast (congrArg (APFSib.Fragment.Tree A sem) (hτσ s)) t', by rw [eff_cast (hτσ s), ht']⟩
  · rintro ⟨t, rfl⟩
    exact effects_carried σ hσ t

end APFSib.TubeSymmetry
