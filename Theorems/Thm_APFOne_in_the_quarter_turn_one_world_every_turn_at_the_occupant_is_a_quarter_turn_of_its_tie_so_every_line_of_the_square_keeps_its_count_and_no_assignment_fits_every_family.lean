/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_in_the_quarter_turn_one_world_every_turn_at_the_occupant_is_a_quarter_turn_of_its_tie_so_every_line_of_the_square_keeps_its_count_and_no_assignment_fits_every_family
title: The square in the quarter-turn one world. Every reading of the square commutes with a quarter turn of the joint, so what can be found on a line is unchanged by one; every list of turns leaves each joint a quarter turn of what it was; so after any turns at the occupant, its tie is a quarter turn of the tied pair, on every line what is found from it keeps the line's count, and no assignment of the nine readings fits every family read from it
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 08:58 Pacific: "yes, do both". The note of pass 239.
 Def_APFOne_TheNineReadingsOfTheTiedPairReadFamilyByFamily and its theorems (pass 226). Sib's tick through
 links and its theorems (turnJointAt, jointPow, iPow, and how each way's turn is a turn at each pair of
 places). Def_APFOne_TheQuarterTurnOneWorldAWaysNumberTurnedPlaceByPlaceAndTicksThatReadQuarterTurnLinks.
status: Every statement is about the SUPPLIED quarter-turn one world and the SUPPLIED frames of pass 226.
 Nothing is derived from the inputs. The frames as quantum form are not derived.
statement: in words.
 1. A quarter turn commutes with the multiplication of a number by any two whole numbers, and with the sum of
    two numbers.
 2. Each operation of the square on the first way, and on the second, commutes with a quarter turn of the
    joint, and so with any count of quarter turns.
 3. The square's gain of a side by the second way commutes with any count of quarter turns.
 4. So every reading of the nine commutes with any count of quarter turns of the joint.
 5. A joint is not nought exactly when it is not the nought joint.
 6. So what can be found in turn on any line is the same from a joint and from any quarter turn of it.
 7. Two counts of quarter turns of a joint are their sum.
 8. After any list of turns of either way at any places, the joint at each pair of places is a quarter turn
    of what it was.
 9. At the occupant at even links, the joint at its place is the tied pair.
 10. So after any list of turns there, the occupant's tie is a quarter turn of the tied pair.
 11. On every line, whatever can be found in turn from it keeps the line's count.
 12. No assignment of the nine readings fits every family read from it.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim of entanglement. Nothing here is a gauge group or a field.
-/
import Theorems.Thm_APFOne_read_family_by_family_the_one_worlds_tie_meets_every_line_of_the_square_and_no_assignment_of_the_nine_readings_fits_every_family
import Theorems.Thm_APFOne_in_the_quarter_turn_one_world_a_way_turned_place_by_place_with_its_links_carries_every_word_at_even_links_it_is_the_one_world_and_the_sign_is_its_even_case

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.TwoWays APFOne.TheSquare APFSib.Links APFB06.ByTheTie.Square

namespace APFOne.Quarter

/-- 1. A quarter turn commutes with a multiplication by two whole numbers. -/
theorem iTurn_cmul (c1 c2 : ℤ) (b : Num4) : iTurn (cmul c1 c2 b) = cmul c1 c2 (iTurn b) := by
  rw [iTurn_apply, iTurn_apply]; simp only [cmul]; ext <;> simp <;> ring

/-- And with a sum. -/
theorem iTurn_nadd (a b : Num4) : iTurn (nadd a b) = nadd (iTurn a) (iTurn b) := by
  rw [iTurn_apply, iTurn_apply, iTurn_apply]; simp only [nadd]; ext <;> simp <;> ring

/-- 2. An operation on the first way commutes with a quarter turn of the joint. -/
theorem actFirst_commutes_with_the_quarter_turn (A B : Num4) :
    Function.Commute (actFirst A B) (Prod.map iTurn iTurn) := by
  intro J
  simp only [Prod.map, actFirst, iTurn_cmul, iTurn_nadd]

/-- An operation on the second way commutes with a quarter turn of the joint. -/
theorem actSecond_commutes_with_the_quarter_turn (A B : Num4) :
    Function.Commute (actSecond A B) (Prod.map iTurn iTurn) := by
  intro J
  simp only [Prod.map, actSecond, opOn, nadd, cmul, iTurn_apply]
  refine Prod.ext ?_ ?_ <;> ext <;> simp only <;> ring

theorem jointPow_actFirst (n : ZMod 4) (A B : Num4) (J : Joint2) :
    actFirst A B (jointPow n J) = jointPow n (actFirst A B J) := by
  rw [jointPow_eq_iterate, jointPow_eq_iterate]
  exact ((actFirst_commutes_with_the_quarter_turn A B).iterate_right n.val) J

theorem jointPow_actSecond (n : ZMod 4) (A B : Num4) (J : Joint2) :
    actSecond A B (jointPow n J) = jointPow n (actSecond A B J) := by
  rw [jointPow_eq_iterate, jointPow_eq_iterate]
  exact ((actSecond_commutes_with_the_quarter_turn A B).iterate_right n.val) J

/-- 3. The square's gain of a side by the second way commutes with any count of quarter turns. -/
theorem jointPow_gainSecond_of_the_square (n : ZMod 4) (s : Bool) (J : Joint2) :
    APFOne.TheSquare.gainSecond s (jointPow n J) = jointPow n (APFOne.TheSquare.gainSecond s J) := by
  simp only [APFOne.TheSquare.gainSecond, jointPow, iPow_partOn]

/-- 4. Every reading of the nine commutes with any count of quarter turns of the joint. -/
theorem every_reading_commutes_with_a_quarter_turn_of_the_joint (n : ZMod 4) (r : Rd) (v : Bool)
    (J : Joint2) : readOne r v (jointPow n J) = jointPow n (readOne r v J) := by
  cases r <;> simp only [readOne, readFirst, readSecond, readPair, jointPow_actFirst, jointPow_actSecond,
    jointPow_gainFirst, jointPow_gainSecond_of_the_square, jointPow_gainPair]

/-- 5. A joint is not nought exactly when it is not the nought joint. -/
theorem nonzero_iff_ne_zeroJ (J : Joint2) : nonzero J ↔ J ≠ APFPaper6.TwoWaysGrid.zeroJ := by
  rcases J with ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩
  simp only [nonzero, APFPaper6.TwoWaysGrid.zeroJ, ne_eq, Prod.mk.injEq, Num4.mk.injEq, and_assoc]

/-- 6. What can be found in turn on a line is the same from a joint and from any quarter turn of it. -/
theorem what_can_be_found_on_a_line_is_unchanged_by_a_quarter_turn_of_the_joint (n : ZMod 4)
    (isRow : Bool) (k : Fin 3) (J : Joint2) (v : Fin 3 → Bool) :
    foundOnLine isRow k (jointPow n J) v ↔ foundOnLine isRow k J v := by
  unfold foundOnLine
  rw [every_reading_commutes_with_a_quarter_turn_of_the_joint,
    every_reading_commutes_with_a_quarter_turn_of_the_joint,
    every_reading_commutes_with_a_quarter_turn_of_the_joint, nonzero_iff_ne_zeroJ, nonzero_iff_ne_zeroJ,
    ne_eq, ne_eq, jointPow_eq_zeroJ_iff]

/-- 7. Two counts of quarter turns of a joint are their sum. -/
theorem jointPow_jointPow (a b : ZMod 4) (J : Joint2) : jointPow a (jointPow b J) = jointPow (a + b) J := by
  simp only [jointPow, iPow_add]

/-- 8. After any list of turns, the joint at each pair of places is a quarter turn of what it was. -/
theorem after_any_turns_each_joint_is_a_quarter_turn_of_what_it_was {c : APFOne.Ctx} (x : StQ c)
    (turns : List (Bool × (V3 → ZMod 4))) (a b : V3) :
    ∃ n : ZMod 4, (turns.foldr (fun wg y => gaugeQO wg.1 wg.2 y) x).1.1.2 a b = jointPow n (x.1.1.2 a b) := by
  induction turns with
  | nil => exact ⟨0, rfl⟩
  | cons wg turns ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨w, g⟩ := wg
    rw [List.foldr_cons]
    cases w
    · refine ⟨g b + n, ?_⟩
      show turnSecondAtEach g _ a b = _
      rw [(each_way_turned_place_by_place_is_the_joint_turned_at_each_pair_of_places g _).2]
      show jointPow (g b) _ = _
      rw [hn, jointPow_jointPow]
    · refine ⟨g a + n, ?_⟩
      show turnFirstAtEach g _ a b = _
      rw [(each_way_turned_place_by_place_is_the_joint_turned_at_each_pair_of_places g _).1]
      show jointPow (g a) _ = _
      rw [hn, jointPow_jointPow]

/-- 9. At the occupant at even links, the joint at its place is the tied pair. -/
theorem at_the_occupant_the_joint_at_its_place_is_the_tied_pair (p0 : V3) (c : APFOne.Ctx) :
    (evenQO (APFOne.occAt p0 c)).1.1.2 p0 p0 = singlet := by
  show APFPaper6.TwoWaysGrid.onlyAtJ p0 p0 singlet p0 p0 = singlet
  simp [APFPaper6.TwoWaysGrid.onlyAtJ]

/-- 10. After any list of turns at the occupant, its tie is a quarter turn of the tied pair. -/
theorem after_any_turns_at_the_occupant_its_tie_is_a_quarter_turn_of_the_tied_pair (p0 : V3)
    (c : APFOne.Ctx) (turns : List (Bool × (V3 → ZMod 4))) :
    ∃ n : ZMod 4,
      (turns.foldr (fun wg y => gaugeQO wg.1 wg.2 y) (evenQO (APFOne.occAt p0 c))).1.1.2 p0 p0 =
        jointPow n singlet := by
  obtain ⟨n, hn⟩ := after_any_turns_each_joint_is_a_quarter_turn_of_what_it_was
    (evenQO (APFOne.occAt p0 c)) turns p0 p0
  exact ⟨n, by rw [hn, at_the_occupant_the_joint_at_its_place_is_the_tied_pair]⟩

/-- 11. After any turns at the occupant, on every line whatever is found from its tie keeps the line's
count. -/
theorem after_any_turns_at_the_occupant_on_every_line_what_is_found_from_its_tie_keeps_the_lines_count
    (p0 : V3) (c : APFOne.Ctx) (turns : List (Bool × (V3 → ZMod 4))) (isRow : Bool) (k : Fin 3)
    (v : Fin 3 → Bool)
    (h : foundOnLine isRow k
      ((turns.foldr (fun wg y => gaugeQO wg.1 wg.2 y) (evenQO (APFOne.occAt p0 c))).1.1.2 p0 p0) v) :
    xor (xor (v 0) (v 1)) (v 2) = lineTarget isRow k := by
  obtain ⟨n, hn⟩ := after_any_turns_at_the_occupant_its_tie_is_a_quarter_turn_of_the_tied_pair p0 c turns
  rw [hn, what_can_be_found_on_a_line_is_unchanged_by_a_quarter_turn_of_the_joint] at h
  exact on_every_line_what_is_found_from_the_tie_keeps_the_lines_count isRow k v h

/-- 12. After any turns at the occupant, no assignment of the nine readings fits every family read from
its tie. -/
theorem after_any_turns_at_the_occupant_no_assignment_of_the_nine_readings_fits_every_family_read_from_its_tie
    (p0 : V3) (c : APFOne.Ctx) (turns : List (Bool × (V3 → ZMod 4))) :
    ¬ ∃ x : APFB06.ByTheTie.Square.SqS, ∀ (isRow : Bool) (k : Fin 3),
      foundOnLine isRow k
        ((turns.foldr (fun wg y => gaugeQO wg.1 wg.2 y) (evenQO (APFOne.occAt p0 c))).1.1.2 p0 p0)
        (fun i => x (lineCell isRow k i)) := by
  obtain ⟨n, hn⟩ := after_any_turns_at_the_occupant_its_tie_is_a_quarter_turn_of_the_tied_pair p0 c turns
  rw [hn]
  simp only [what_can_be_found_on_a_line_is_unchanged_by_a_quarter_turn_of_the_joint]
  exact no_assignment_of_the_nine_readings_fits_every_family_read_from_the_tie

end APFOne.Quarter
