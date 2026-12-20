/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_two_loops_sharing_a_link_add_up_to_the_outer_loop_two_odd_loops_cancel_and_the_outer_frame_alone_cannot_tell_them_apart
title: Two loops sharing a link add up to the outer loop; two odd loops cancel, and the outer frame alone cannot tell
 them apart
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 13:40 ("yes"). The 27 November ring file (the author, 2026-11-27 05:03
 Pacific), whose general lemma a_turn_over_that_every_kept_record_allows_leaves_the_member_raw is used here.
status: theorems on supplied definitions. Research under record 196; no count change.
statement: in words. Four members, five links; two loops of three share link 2; the outer loop goes round all four.
 1. A turn at a member turns that member over and no other.
 2. A turn at a member keeps every string.
 3. A turn at a member keeps both loops and the outer loop.
 4. The records of the loops, the outer loop and the strings are kept by every turn; a record of a side is not.
 5. The outer loop is the two loops added: the shared link counts twice and drops out.
 6. Two odd loops make an even outer loop; an odd and an even loop make an odd one.
 7. The outer loop alone cannot tell two odd loops from no loops: a state with both loops odd and a state with both
    even have the same outer loop.
 8. Each loop is its own three strings added; the outer loop is its four strings added. So reading round the outside
    gives the two loops' sum, and telling them apart needs the string along the shared link as well.
 9. With the outer loop held odd, its four strings cannot all be held even; any three of them can.
 10. With both loops held odd, every member and every link is raw.
note: What it shows. On the 27 November file's own terms, the information held by loops combines by adding. Seen
 from a larger frame, two pieces of loop information can cancel (6, 7): two odd loops look like none from the
 outside. Reading the outside gives only their sum (8); separating them needs the inside link. The threshold of
 the 27 November file carries over to the outer ring (9), and holding the loops leaves every member and link raw (10).
 What it does not show. That these loops are the de Sitter horizon, or any physical ring: the identification is a
 reading. That the order distinction of the Seeker's trial can be moved into a loop: no step here does that. Loops
 here are parities (two values); nothing is said of quarter turns or Gaussian loops.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoLoopsSharingALinkFourMembersFiveLinksTurnsAndRecords
import Theorems.Thm_APFB06_joint_by_the_tie_a_raw_member_leaves_a_tie_a_relation_held_with_every_part_open_needs_a_record_of_the_whole_and_held_differences_close
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFSib.TwoLoops

open APFPaper1.RecordOccupant

/-- A side after a turn, written as the side added to whether it was the member turned. -/
theorem side_after_a_turn (s : Fin 4 → Bool) (i j : Fin 4) :
    (if j = i then !s j else s j) = xor (s j) (decide (j = i)) := by
  by_cases h : j = i <;> simp [h]

/-- 1. A turn at a member turns that member over and no other. -/
theorem a_turn_turns_its_member_over_and_no_other (i : Fin 4) (x : GS2) :
    memberSide i (localTurn i x) = !memberSide i x ∧
      ∀ j : Fin 4, j ≠ i → memberSide j (localTurn i x) = memberSide j x := by
  refine ⟨by simp [memberSide, localTurn], fun j hj => by simp [memberSide, localTurn, hj]⟩

theorem string_after_a_turn (i : Fin 4) (k : Fin 5) (x : GS2) :
    string k (localTurn i x) =
      xor (string k x) (xor (xor (decide (endA k = i)) (touches i k)) (decide (endB k = i))) := by
  obtain ⟨s, l⟩ := x
  simp only [string, localTurn, side_after_a_turn]
  generalize s (endA k) = a
  generalize l k = b
  generalize s (endB k) = c
  generalize decide (endA k = i) = p
  generalize touches i k = q
  generalize decide (endB k = i) = r
  cases a <;> cases b <;> cases c <;> cases p <;> cases q <;> cases r <;> rfl

theorem a_turn_touches_each_string_an_even_number_of_times : ∀ (i : Fin 4) (k : Fin 5),
    xor (xor (decide (endA k = i)) (touches i k)) (decide (endB k = i)) = false := by
  decide

/-- 2. A turn at a member keeps every string. -/
theorem a_turn_keeps_every_string (i : Fin 4) (k : Fin 5) (x : GS2) :
    string k (localTurn i x) = string k x := by
  rw [string_after_a_turn, a_turn_touches_each_string_an_even_number_of_times, Bool.xor_false]

theorem a_turn_touches_each_loop_an_even_number_of_times : ∀ i : Fin 4,
    xor (xor (touches i 0) (touches i 1)) (touches i 2) = false ∧
      xor (xor (touches i 2) (touches i 3)) (touches i 4) = false ∧
      xor (xor (xor (touches i 0) (touches i 1)) (touches i 3)) (touches i 4) = false := by
  decide

/-- 3. A turn at a member keeps both loops and the outer loop. -/
theorem a_turn_keeps_both_loops_and_the_outer_loop (i : Fin 4) (x : GS2) :
    loopA (localTurn i x) = loopA x ∧ loopB (localTurn i x) = loopB x ∧
      outer (localTurn i x) = outer x := by
  obtain ⟨s, l⟩ := x
  obtain ⟨h1, h2, h3⟩ := a_turn_touches_each_loop_an_even_number_of_times i
  simp only [loopA, loopB, outer, localTurn]
  revert h1 h2 h3
  generalize l 0 = a
  generalize l 1 = b
  generalize l 2 = c
  generalize l 3 = d
  generalize l 4 = e
  generalize touches i 0 = p
  generalize touches i 1 = q
  generalize touches i 2 = r
  generalize touches i 3 = t
  generalize touches i 4 = u
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases p <;> cases q <;> cases r <;>
    cases t <;> cases u <;> decide

/-- 4. The records of the loops, the outer loop and the strings are kept by every turn; a record of a side is
not. -/
theorem the_loop_and_string_records_are_kept_by_every_turn_and_a_side_record_is_not :
    (∀ b, UnseenByLocalTurns (.loopAIs b)) ∧ (∀ b, UnseenByLocalTurns (.loopBIs b)) ∧
      (∀ b, UnseenByLocalTurns (.outerIs b)) ∧ (∀ k b, UnseenByLocalTurns (.stringIs k b)) ∧
      ∀ i b, ¬ UnseenByLocalTurns (.sideIs i b) := by
  refine ⟨fun b i x h => ?_, fun b i x h => ?_, fun b i x h => ?_, fun k b i x h => ?_, fun i b h => ?_⟩
  · show loopA (localTurn i x) = b
    rw [(a_turn_keeps_both_loops_and_the_outer_loop i x).1]
    exact h
  · show loopB (localTurn i x) = b
    rw [(a_turn_keeps_both_loops_and_the_outer_loop i x).2.1]
    exact h
  · show outer (localTurn i x) = b
    rw [(a_turn_keeps_both_loops_and_the_outer_loop i x).2.2]
    exact h
  · show string k (localTurn i x) = b
    rw [a_turn_keeps_every_string]
    exact h
  · have := h i (fun _ => b, fun _ => false) rfl
    have e := (a_turn_turns_its_member_over_and_no_other i (fun _ => b, fun _ => false)).1
    change memberSide i _ = b at this
    rw [e] at this
    cases b <;> exact Bool.noConfusion this

/-- 5. The outer loop is the two loops added: the shared link counts twice and drops out. -/
theorem the_outer_loop_is_the_two_loops_added (x : GS2) : outer x = xor (loopA x) (loopB x) := by
  obtain ⟨s, l⟩ := x
  simp only [outer, loopA, loopB]
  generalize l 0 = a
  generalize l 1 = b
  generalize l 2 = c
  generalize l 3 = d
  generalize l 4 = e
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

/-- 6. Two odd loops make an even outer loop; an odd and an even loop make an odd one. -/
theorem two_odd_loops_make_an_even_outer_loop (x : GS2) :
    (loopA x = true → loopB x = true → outer x = false) ∧
      (loopA x = true → loopB x = false → outer x = true) := by
  rw [the_outer_loop_is_the_two_loops_added]
  constructor
  · intro ha hb
    rw [ha, hb]
    rfl
  · intro ha hb
    rw [ha, hb]
    rfl

/-- 7. The outer loop alone cannot tell two odd loops from no loops. -/
theorem the_outer_loop_alone_cannot_tell_two_odd_loops_from_none :
    ∃ x y : GS2, outer x = outer y ∧ loopA x = true ∧ loopB x = true ∧ loopA y = false ∧
      loopB y = false := by
  refine ⟨(fun _ => false, fun k => decide (k = 2)), (fun _ => false, fun _ => false), ?_⟩
  decide

/-- 8. Each loop is its own three strings added; the outer loop is its four strings added. -/
theorem each_loop_is_its_strings_added_and_the_outer_loop_is_its_four_strings_added (x : GS2) :
    xor (xor (string 0 x) (string 1 x)) (string 2 x) = loopA x ∧
      xor (xor (string 2 x) (string 3 x)) (string 4 x) = loopB x ∧
      xor (xor (xor (string 0 x) (string 1 x)) (string 3 x)) (string 4 x) = outer x := by
  obtain ⟨s, l⟩ := x
  show xor (xor (xor (xor (s 0) (l 0)) (s 1)) (xor (xor (s 1) (l 1)) (s 2))) (xor (xor (s 2) (l 2)) (s 0)) =
        xor (xor (l 0) (l 1)) (l 2) ∧
      xor (xor (xor (xor (s 2) (l 2)) (s 0)) (xor (xor (s 2) (l 3)) (s 3))) (xor (xor (s 3) (l 4)) (s 0)) =
        xor (xor (l 2) (l 3)) (l 4) ∧
      xor (xor (xor (xor (xor (s 0) (l 0)) (s 1)) (xor (xor (s 1) (l 1)) (s 2)))
          (xor (xor (s 2) (l 3)) (s 3))) (xor (xor (s 3) (l 4)) (s 0)) =
        xor (xor (xor (l 0) (l 1)) (l 3)) (l 4)
  generalize s 0 = a
  generalize s 1 = b
  generalize s 2 = c
  generalize s 3 = d
  generalize l 0 = e
  generalize l 1 = f
  generalize l 2 = g
  generalize l 3 = h
  generalize l 4 = j
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;>
    cases j <;> decide

/-- 9. With the outer loop held odd, its four strings cannot all be held even; any three of them can. -/
theorem with_the_outer_loop_odd_its_four_strings_cannot_all_be_held_even_and_any_three_can :
    allowed allows2 {.outerIs true, .stringIs 0 false, .stringIs 1 false, .stringIs 3 false,
        .stringIs 4 false} = ∅ ∧
      ∀ k : Fin 5, k ≠ 2 → (allowed allows2
        (({.outerIs true, .stringIs 0 false, .stringIs 1 false, .stringIs 3 false, .stringIs 4 false} :
          Finset Rec2).erase (.stringIs k false))).Nonempty := by
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_, fun k hk => ?_⟩
  · have h0 : outer x = true := hx (.outerIs true) (by simp)
    have s0 : string 0 x = false := hx (.stringIs 0 false) (by simp)
    have s1 : string 1 x = false := hx (.stringIs 1 false) (by simp)
    have s3 : string 3 x = false := hx (.stringIs 3 false) (by simp)
    have s4 : string 4 x = false := hx (.stringIs 4 false) (by simp)
    have := (each_loop_is_its_strings_added_and_the_outer_loop_is_its_four_strings_added x).2.2
    rw [s0, s1, s3, s4, h0] at this
    exact Bool.noConfusion this
  · refine ⟨(fun _ => false, fun j => decide (j = k)), ?_⟩
    intro r hr
    revert r
    fin_cases k
    · decide
    · decide
    · exact absurd rfl hk
    · decide
    · decide

/-- 10. With both loops held odd, every member and every link is raw. -/
theorem with_both_loops_held_odd_every_member_and_every_link_is_raw :
    (allowed allows2 {.loopAIs true, .loopBIs true}).Nonempty ∧
      (∀ i, NoSide memberSide allows2 {.loopAIs true, .loopBIs true} i) ∧
      ∀ k, NoSide linkValue allows2 {.loopAIs true, .loopBIs true} k := by
  have hne : (allowed allows2 {.loopAIs true, .loopBIs true}).Nonempty := by
    refine ⟨(fun _ => false, fun k => decide (k = 2)), fun r hr => ?_⟩
    revert r
    decide
  have hrec := the_loop_and_string_records_are_kept_by_every_turn_and_a_side_record_is_not
  have hkeep : ∀ (i : Fin 4) (x : GS2), x ∈ allowed allows2 {.loopAIs true, .loopBIs true} →
      localTurn i x ∈ allowed allows2 {.loopAIs true, .loopBIs true} := by
    intro i x hx r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hrec.1 true i x (hx _ (by simp))
    · exact hrec.2.1 true i x (hx _ (by simp))
  refine ⟨hne, fun i => ?_, fun k => ?_⟩
  · exact APFB06.ByTheTie.a_turn_over_that_every_kept_record_allows_leaves_the_member_raw memberSide allows2
      _ i (localTurn i) (hkeep i) (fun x => (a_turn_turns_its_member_over_and_no_other i x).1) hne
  · refine APFB06.ByTheTie.a_turn_over_that_every_kept_record_allows_leaves_the_member_raw linkValue allows2
      _ k (localTurn (endA k)) (hkeep (endA k)) (fun x => ?_) hne
    have ht : ∀ k : Fin 5, touches (endA k) k = true := by decide
    simp only [linkValue, localTurn, ht, Bool.xor_true]

end APFSib.TwoLoops
