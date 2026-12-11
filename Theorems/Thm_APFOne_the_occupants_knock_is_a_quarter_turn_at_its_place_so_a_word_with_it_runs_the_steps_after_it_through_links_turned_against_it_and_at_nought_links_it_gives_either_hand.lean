/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-08; not gated, not reviewed)
name: APFOne_the_occupants_knock_is_a_quarter_turn_at_its_place_so_a_word_with_it_runs_the_steps_after_it_through_links_turned_against_it_and_at_nought_links_it_gives_either_hand
title: The occupant's knock is a quarter turn of its place alone, and the common knock a quarter turn of every place. A word with no making carries a turn at each place through links turned to match, so a knock and then a word is the word run through links turned against the knock, and then the knock: the knock is a change of the links at its moment. Through links turned from nought, no three tables of ticks and the common knock have a hand. At nought links, five steps with the occupant's knock one step ahead have hand two, and one step behind, minus two
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 16:36 Pacific: "we need to derive these answers",
 after call 53 was put to him: Sib's 260, that at nought links the occupant's knock gives the unit (rows 479,
 480 and 488), so the target forces an odd count only if a place's unit comes from its links. Sib's turnAtEach,
 turnLinks and her theorem that the tick through turned links carries the turned field. Row 497 (tables, their
 hand, links turned over). Row 501 (one tick as complex numbers; a hand is the real part of the off corner).
status: PROVED as stated, about the SUPPLIED world's own run of row 492. Nothing is derived from the inputs.
statement: in words.
 1. The occupant's knock at q is the turn of q alone by one quarter turn. The common knock is the turn of every
    place by one quarter turn.
 2. A word with no making, run through links turned to go with a turn at each place, carries that turn: it
    runs the turned field to the turned run.
 3. So a knock at q and then a word with no making is the word run through links turned against the knock at
    q, and then the knock. A word with the knock among its steps runs the steps after it through links turned
    against it. The knock is a change of the links at its moment, by the turn at its place.
 4. Every table a word with no making reads is the same through links turned to go with a turn at each place.
 5. At nought links, and through every turn of them, no three tables of ticks and the common knock have a
    hand (row 497, with nought links their own turning over).
 6. At nought links, the five steps tick along the first axis, the occupant's knock one step ahead along it,
    tick along the first axis, and two ticks along the second, read back at the origin with the axis, have rows
    minus one plus i, twice. Their hand against the side reading and one tick read ahead is two. With the knock
    one step behind it is minus two.
note: What it shows. The knock gives a place the unit in the same way an odd loop does: it turns one of two ways
 by a quarter turn against the other before they meet again, here at the knock's moment rather than round a
 square of links. Where the knock stands, one step ahead or behind, sets the hand, so the knock gives either
 hand. The world's own steps with no occupant's knock see a hand only through flux. By script (package): no word
 of four steps or fewer with one occupant's knock has a hand at the origin at nought links; there are 78 of
 five steps, each with hand plus or minus two, and each agrees with its run through links turned against the
 knock. What it is not: a ruling on whether a place's unit comes from its links or from the occupant's knock,
 or a price for either. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_OneAtAPlaceAndNoughtElsewhereLinksTurnedToGoWithATurnAtEachPlaceAndAListOfStepsWithNoMaking
import Theorems.Thm_APFSib_the_grids_tick_read_through_quarter_turn_links_carries_a_quarter_turn_made_place_by_place_and_no_tick_through_links_carries_a_side_exchange
import Theorems.Thm_APFOne_through_the_links_turned_over_every_hand_of_three_tables_is_reversed_so_under_the_checkerboard_hands_it_turns_over_one_cell_over_and_under_the_tube_form_it_does_not
import Mathlib.Tactic.Linarith
import Theorems.Thm_APFOne_the_four_loop_tables_at_a_place_read_the_flux_beside_it_as_a_quarter_turn_so_they_see_the_unit_just_where_that_flux_is_odd_and_under_K_the_target_makes_every_count_odd

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.AWaysCarrying APFOne.TheHandOfAPlace
  APFOne.SibsCarryingByComplexMultiples

namespace APFOne.KnockAsTurn

theorem iPow_one_eq (q : Num4) : iPow 1 q = iTurn q := rfl

theorem iTurn_iPow_comm (n : ZMod 4) (q : Num4) : iTurn (iPow n q) = iPow n (iTurn q) :=
  (Function.Commute.iterate_self iTurn n.val q).symm

theorem the_occupants_knock_is_a_quarter_turn_at_its_place_alone (q : V3) (ψ : V3 → Num4) :
    knockAtW q ψ = turnAtEach (dotAt q) ψ := by
  funext p
  simp only [knockAtW, turnAtEach, dotAt]
  split_ifs <;> rfl

theorem the_common_knock_is_a_quarter_turn_at_every_place (ψ : V3 → Num4) :
    (fun p => iTurn (ψ p)) = turnAtEach (fun _ => 1) ψ := rfl

theorem linksTurned_back (g : V3 → ZMod 4) (L : Fin 3 → V3 → ZMod 4) :
    linksTurned g (linksTurned (fun p => -g p) L) = L := by
  funext k p
  simp only [linksTurned, turnLinks]
  ring

theorem unmade_tail (st : WorldStep) (l : List WorldStep) (h : Unmade (st :: l)) : Unmade l :=
  fun st' hst' => h st' (List.mem_cons_of_mem st hst')

theorem moveless_unmade (l : List WorldStep) (h : Moveless l) : Unmade l := by
  intro st hst
  rcases h st hst with e | ⟨k, e⟩
  · exact Or.inr (Or.inl e)
  · exact Or.inl ⟨k, e⟩

theorem a_word_with_no_making_carries_a_turn_at_each_place_through_links_turned_to_match
    (g : V3 → ZMod 4) (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (hl : Unmade l) (ψ : V3 → Num4) :
    runW (linksTurned g L) l (turnAtEach g ψ) = turnAtEach g (runW L l ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons st l ih =>
    have hl' := unmade_tail st l hl
    rcases hl st List.mem_cons_self with ⟨k, rfl⟩ | rfl | ⟨q, rfl⟩
    · show runW (linksTurned g L) l (tickThrough k (turnLinks k g (L k)) (turnAtEach g ψ)) = _
      rw [the_tick_through_turned_links_carries_a_quarter_turn_made_place_by_place]
      exact ih hl' _
    · show runW (linksTurned g L) l (fun p => iTurn (turnAtEach g ψ p)) = _
      have e : (fun p => iTurn (turnAtEach g ψ p)) = turnAtEach g (fun p => iTurn (ψ p)) := by
        funext p; simp only [turnAtEach]; exact iTurn_iPow_comm (g p) (ψ p)
      rw [e]
      exact ih hl' _
    · show runW (linksTurned g L) l (knockAtW q (turnAtEach g ψ)) = _
      have e : knockAtW q (turnAtEach g ψ) = turnAtEach g (knockAtW q ψ) := by
        funext p; simp only [knockAtW, turnAtEach]; split_ifs
        · exact iTurn_iPow_comm (g p) (ψ p)
        · rfl
      rw [e]
      exact ih hl' _

theorem a_knock_then_a_word_is_the_word_through_links_turned_against_the_knock_then_the_knock
    (L : Fin 3 → V3 → ZMod 4) (q : V3) (l : List WorldStep) (hl : Unmade l) (ψ : V3 → Num4) :
    runW L (.knockAt q :: l) ψ =
      turnAtEach (dotAt q) (runW (linksTurned (fun p => -dotAt q p) L) l ψ) := by
  show runW L l (knockAtW q ψ) = _
  rw [the_occupants_knock_is_a_quarter_turn_at_its_place_alone]
  conv_lhs => rw [← linksTurned_back (dotAt q) L]
  exact a_word_with_no_making_carries_a_turn_at_each_place_through_links_turned_to_match _ _ l hl ψ

theorem runW_append (L : Fin 3 → V3 → ZMod 4) (l1 l2 : List WorldStep) (ψ : V3 → Num4) :
    runW L (l1 ++ l2) ψ = runW L l2 (runW L l1 ψ) := by
  induction l1 generalizing ψ with
  | nil => rfl
  | cons st l ih =>
    cases st <;> exact ih _

theorem a_word_with_the_occupants_knock_runs_the_steps_after_it_through_links_turned_against_the_knock
    (L : Fin 3 → V3 → ZMod 4) (l1 l2 : List WorldStep) (q : V3) (hl : Unmade l2) (ψ : V3 → Num4) :
    runW L (l1 ++ .knockAt q :: l2) ψ =
      turnAtEach (dotAt q) (runW (linksTurned (fun p => -dotAt q p) L) l2 (runW L l1 ψ)) := by
  rw [runW_append, a_knock_then_a_word_is_the_word_through_links_turned_against_the_knock_then_the_knock _ _ _ hl]

theorem onlyAt_as_a_turn (g : V3 → ZMod 4) (p : V3) (v : Num4) :
    onlyAt p v = turnAtEach g (onlyAt p (iPow (-g p) v)) := by
  funext x
  simp only [turnAtEach, onlyAt]
  split_ifs with h
  · subst h; rw [← iPow_add, add_neg_cancel]; rfl
  · rw [iPow_zero_num]

theorem a_turn_at_each_place_reads_alike_at_a_place (g : V3 → ZMod 4) (L : Fin 3 → V3 → ZMod 4)
    (l : List WorldStep) (hl : Unmade l) (p q : V3) (s : Bool) (v : Num4) :
    partC s (runW (linksTurned g L) l (onlyAt p v) q) =
      Complex.I ^ (g q - g p).val * partC s (runW L l (onlyAt p v) q) := by
  have e : runW (linksTurned g L) l (onlyAt p v) =
      turnAtEach g (fun x => iPow (-g p) (runW L l (onlyAt p v) x)) := by
    conv_lhs => rw [onlyAt_as_a_turn g p v]
    rw [a_word_with_no_making_carries_a_turn_at_each_place_through_links_turned_to_match g L l hl,
      iPow_onlyAt, run_iPow]
  rw [e]
  simp only [turnAtEach]
  rw [← iPow_add, partC_iPow, sub_eq_add_neg]

theorem every_table_is_the_same_through_links_turned_to_go_with_a_turn_at_each_place (g : V3 → ZMod 4)
    (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (hl : Unmade l) (p q : V3) (s : Bool) :
    table (linksTurned g L) l p q s = table L l p q s := by
  funext i j
  have hr : ∀ i : Fin 2, readRow (linksTurned g L) l p q s i = Complex.I ^ (g q - g p).val * readRow L l p q s i := by
    intro i
    fin_cases i
    · exact a_turn_at_each_place_reads_alike_at_a_place g L l hl p q s _
    · exact a_turn_at_each_place_reads_alike_at_a_place g L l hl p q s _
  simp only [table, hr, star_mul']
  calc star (Complex.I ^ (g q - g p).val) * star (readRow L l p q s i) *
          (Complex.I ^ (g q - g p).val * readRow L l p q s j)
        = (star (Complex.I ^ (g q - g p).val) * Complex.I ^ (g q - g p).val) *
            (star (readRow L l p q s i) * readRow L l p q s j) := by ring
    _ = star (readRow L l p q s i) * readRow L l p q s j := by rw [star_I_pow_mul, one_mul]

theorem negL_nought : negL (fun _ _ => (0 : ZMod 4)) = fun _ _ => 0 := by
  funext k p; simp [negL]

theorem at_nought_links_no_three_tables_of_ticks_and_the_common_knock_have_a_hand
    (l1 l2 l3 : List WorldStep) (h1 : Moveless l1) (h2 : Moveless l2) (h3 : Moveless l3) (p q1 q2 q3 : V3)
    (s1 s2 s3 : Bool) :
    hand (table (fun _ _ => 0) l1 p q1 s1) (table (fun _ _ => 0) l2 p q2 s2) (table (fun _ _ => 0) l3 p q3 s3) = 0 := by
  have h := through_the_links_turned_over_every_hand_of_three_tables_is_reversed (fun _ _ => 0) l1 l2 l3 h1 h2 h3
    p q1 q2 q3 s1 s2 s3
  rw [negL_nought] at h
  linarith

theorem through_links_turned_from_nought_no_three_tables_of_ticks_and_the_common_knock_have_a_hand
    (g : V3 → ZMod 4) (l1 l2 l3 : List WorldStep) (h1 : Moveless l1) (h2 : Moveless l2) (h3 : Moveless l3)
    (p q1 q2 q3 : V3) (s1 s2 s3 : Bool) :
    hand (table (linksTurned g (fun _ _ => 0)) l1 p q1 s1) (table (linksTurned g (fun _ _ => 0)) l2 p q2 s2)
      (table (linksTurned g (fun _ _ => 0)) l3 p q3 s3) = 0 := by
  rw [every_table_is_the_same_through_links_turned_to_go_with_a_turn_at_each_place g _ l1 (moveless_unmade l1 h1),
    every_table_is_the_same_through_links_turned_to_go_with_a_turn_at_each_place g _ l2 (moveless_unmade l2 h2),
    every_table_is_the_same_through_links_turned_to_go_with_a_turn_at_each_place g _ l3 (moveless_unmade l3 h3)]
  exact at_nought_links_no_three_tables_of_ticks_and_the_common_knock_have_a_hand l1 l2 l3 h1 h2 h3 p q1 q2 q3 s1 s2 s3

theorem partC_knockAt (s : Bool) (q : V3) (ψ : V3 → Num4) (p : V3) :
    partC s (knockAtW q ψ p) = if p.x = q.x ∧ p.y = q.y ∧ p.z = q.z then Complex.I * partC s (ψ p) else partC s (ψ p) := by
  simp only [knockAtW]
  split_ifs
  · rw [← iPow_one_eq, partC_iPow, show (1 : ZMod 4).val = 1 from rfl, pow_one]
  · rfl

theorem the_rows_of_the_word_with_the_knock_one_step_ahead :
    partC true (runW (fun _ _ => 0) [.tick 0, .knockAt ⟨1, 0, 0⟩, .tick 0, .tick 1, .tick 1]
        (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩) ⟨0, 0, 0⟩) = -1 + Complex.I ∧
    partC true (runW (fun _ _ => 0) [.tick 0, .knockAt ⟨1, 0, 0⟩, .tick 0, .tick 1, .tick 1]
        (onlyAt ⟨0, 0, 0⟩ ⟨0, 0, 1, 0⟩) ⟨0, 0, 0⟩) = -1 + Complex.I := by
  constructor
  · show partC true (tickThrough 1 (fun _ => 0) (tickThrough 1 (fun _ => 0) (tickThrough 0 (fun _ => 0)
      (knockAtW ⟨1, 0, 0⟩ (tickThrough 0 (fun _ => 0) (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩))))) ⟨0, 0, 0⟩) = _
    simp only [tick_true, tick_false, partC_knockAt, partC_onlyAt, behind, ahead, qtC_zero, neg_zero]
    simp [partC, toC]
    ring_nf
    try simp only [Complex.I_sq]
    try simp only [I_cube]
    try simp only [Complex.I_pow_four]
    try ring_nf
  · show partC true (tickThrough 1 (fun _ => 0) (tickThrough 1 (fun _ => 0) (tickThrough 0 (fun _ => 0)
      (knockAtW ⟨1, 0, 0⟩ (tickThrough 0 (fun _ => 0) (onlyAt ⟨0, 0, 0⟩ ⟨0, 0, 1, 0⟩))))) ⟨0, 0, 0⟩) = _
    simp only [tick_true, tick_false, partC_knockAt, partC_onlyAt, behind, ahead, qtC_zero, neg_zero]
    simp [partC, toC]
    ring_nf
    try simp only [Complex.I_sq]
    try simp only [I_cube]
    try simp only [Complex.I_pow_four]
    try ring_nf

theorem the_rows_of_the_word_with_the_knock_one_step_behind :
    partC true (runW (fun _ _ => 0) [.tick 0, .knockAt ⟨-1, 0, 0⟩, .tick 0, .tick 1, .tick 1]
        (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩) ⟨0, 0, 0⟩) = 1 - Complex.I ∧
    partC true (runW (fun _ _ => 0) [.tick 0, .knockAt ⟨-1, 0, 0⟩, .tick 0, .tick 1, .tick 1]
        (onlyAt ⟨0, 0, 0⟩ ⟨0, 0, 1, 0⟩) ⟨0, 0, 0⟩) = -1 + Complex.I := by
  constructor
  · show partC true (tickThrough 1 (fun _ => 0) (tickThrough 1 (fun _ => 0) (tickThrough 0 (fun _ => 0)
      (knockAtW ⟨-1, 0, 0⟩ (tickThrough 0 (fun _ => 0) (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩))))) ⟨0, 0, 0⟩) = _
    simp only [tick_true, tick_false, partC_knockAt, partC_onlyAt, behind, ahead, qtC_zero, neg_zero]
    simp [partC, toC]
    ring_nf
    try simp only [Complex.I_sq]
    try simp only [I_cube]
    try simp only [Complex.I_pow_four]
    try ring_nf
  · show partC true (tickThrough 1 (fun _ => 0) (tickThrough 1 (fun _ => 0) (tickThrough 0 (fun _ => 0)
      (knockAtW ⟨-1, 0, 0⟩ (tickThrough 0 (fun _ => 0) (onlyAt ⟨0, 0, 0⟩ ⟨0, 0, 1, 0⟩))))) ⟨0, 0, 0⟩) = _
    simp only [tick_true, tick_false, partC_knockAt, partC_onlyAt, behind, ahead, qtC_zero, neg_zero]
    simp [partC, toC]
    ring_nf
    try simp only [Complex.I_sq]
    try simp only [I_cube]
    try simp only [Complex.I_pow_four]
    try ring_nf

theorem at_nought_links_the_word_with_the_knock_one_step_ahead_has_hand_two :
    hand (table (fun _ _ => 0) [] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true)
      (table (fun _ _ => 0) [.tick 0] ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) true)
      (table (fun _ _ => 0) [.tick 0, .knockAt ⟨1, 0, 0⟩, .tick 0, .tick 1, .tick 1] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true) = 2 := by
  obtain ⟨r0, r1⟩ := the_rows_of_the_word_with_the_knock_one_step_ahead
  rw [the_hand_at_a_place, the_off_corner, r0, r1]
  simp [Complex.star_def, Complex.mul_re]
  norm_num

theorem at_nought_links_the_word_with_the_knock_one_step_behind_has_hand_minus_two :
    hand (table (fun _ _ => 0) [] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true)
      (table (fun _ _ => 0) [.tick 0] ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) true)
      (table (fun _ _ => 0) [.tick 0, .knockAt ⟨-1, 0, 0⟩, .tick 0, .tick 1, .tick 1] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true) = -2 := by
  obtain ⟨r0, r1⟩ := the_rows_of_the_word_with_the_knock_one_step_behind
  rw [the_hand_at_a_place, the_off_corner, r0, r1]
  simp [Complex.star_def, Complex.mul_re]
  norm_num

end APFOne.KnockAsTurn
