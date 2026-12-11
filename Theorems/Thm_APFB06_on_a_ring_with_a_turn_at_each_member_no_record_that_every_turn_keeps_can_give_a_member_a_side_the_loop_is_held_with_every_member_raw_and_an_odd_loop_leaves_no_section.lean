/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFB06_on_a_ring_with_a_turn_at_each_member_no_record_that_every_turn_keeps_can_give_a_member_a_side_the_loop_is_held_with_every_member_raw_and_an_odd_loop_leaves_no_section
title: On a ring of three members and three links with a turn at each member: a turn keeps every string and the loop; no record that every turn keeps can give a member a side; under such records every member and link is raw; the loop held is joint by the tie over the links; and with the loop odd the three strings cannot all be held even though any two can
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 05:03 Pacific (see
 Def_APFB06_LocalTurnsOnARingAndASquareOfReadingsOfAPair). A direction. No ruling.
 NOTE_gauge_on_the_occupant_2026-11-14: "Gauge is the set of moves that no kept record sees"; GQL-1 "no
 enforceable separator pins a position along a gauge orbit"; GQL-2 "gauging restricts what can be pinned; a
 global symmetry does not"; the stronger raw form "needs record sets that cannot all be kept together".
 NOTE_builder_pass224 section 4 (the two limits). Thm_APFB06_joint_by_the_tie_a_raw_member_leaves_a_tie_a_relation_held_with_every_part_open_needs_a_record_of_the_whole_and_held_differences_close
 (statement 11, a turn-over kept by every kept record leaves the member raw).
status: Every statement is about the SUPPLIED ring of Def_APFB06_LocalTurnsOnARingAndASquareOfReadingsOfAPair.
 Nothing is derived from the inputs. The shape matched is that of a lattice gauge theory with two values
 on one loop, on general knowledge; nothing here is a gauge group or a field.
statement: in words.
 1. A turn at a member turns that member over and no other member.
 2. A turn at a member keeps every string and the loop.
 3. The records of the loop and of the strings are kept by every turn; a record of a member's side is not.
 4. No record that every turn keeps can give a member a side.
 5. Where every kept record is kept by every turn and some state is allowed, every member and every link
    is raw.
 6. The three strings add up to the loop.
 7. The loop held by its record, at either value, is joint by the tie over the links, with every member raw.
 8. With the loop held odd, the three strings cannot all be held even; any two of them can.
 9. With the three strings held even, the loop is held even.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. A joint record is not claimed to be, or to give, entanglement (ruling record of
 2026-11-17).
-/
import Definitions.Def_APFB06_LocalTurnsOnARingAndASquareOfReadingsOfAPair
import Theorems.Thm_APFB06_joint_by_the_tie_a_raw_member_leaves_a_tie_a_relation_held_with_every_part_open_needs_a_record_of_the_whole_and_held_differences_close
import Mathlib.Tactic.FinCases

set_option autoImplicit false

open APFPaper1.RecordOccupant

namespace APFB06.ByTheTie.Ring

/-- 1. A turn at a member turns that member over and no other member. -/
theorem a_turn_at_a_member_turns_that_member_over_and_no_other (i : Fin 3) (x : GS) :
    memberSide i (localTurn i x) = !memberSide i x ∧
      ∀ j : Fin 3, j ≠ i → memberSide j (localTurn i x) = memberSide j x := by
  refine ⟨by simp [memberSide, localTurn], fun j hj => by simp [memberSide, localTurn, hj]⟩

theorem a_turn_at_a_member_turns_its_own_link_over (k : Fin 3) (x : GS) :
    linkValue k (localTurn k x) = !linkValue k x := by
  simp [linkValue, localTurn]

/-- 2. A turn at a member keeps every string and the loop. -/
theorem a_turn_at_a_member_keeps_every_string_and_the_loop (i k : Fin 3) (x : GS) :
    string k (localTurn i x) = string k x ∧ loop (localTurn i x) = loop x := by
  obtain ⟨s, l⟩ := x
  constructor
  · fin_cases i <;> fin_cases k <;> simp [string, localTurn]
  · fin_cases i <;> simp [loop, localTurn]

/-- 3. The records of the loop and of the strings are kept by every turn; a record of a side is not. -/
theorem the_loop_and_the_strings_are_unseen_by_local_turns_and_a_side_is_seen :
    (∀ b, UnseenByLocalTurns (.loopIs b)) ∧ (∀ k b, UnseenByLocalTurns (.stringIs k b)) ∧
      ∀ i b, ¬ UnseenByLocalTurns (.sideIs i b) := by
  refine ⟨fun b i x h => ?_, fun k b i x h => ?_, fun i b h => ?_⟩
  · show loop (localTurn i x) = b
    rw [(a_turn_at_a_member_keeps_every_string_and_the_loop i 0 x).2]
    exact h
  · show string k (localTurn i x) = b
    rw [(a_turn_at_a_member_keeps_every_string_and_the_loop i k x).1]
    exact h
  · have := h i (fun _ => b, fun _ => false) rfl
    have e := (a_turn_at_a_member_turns_that_member_over_and_no_other i (fun _ => b, fun _ => false)).1
    change memberSide i _ = b at this
    rw [e] at this
    cases b <;> exact Bool.noConfusion this

/-- 4. No record that every turn keeps can give a member a side. -/
theorem no_record_that_every_turn_keeps_can_give_a_member_a_side (r : GRec) (hr : UnseenByLocalTurns r)
    (i : Fin 3) (b : Bool) : ¬ Pins memberSide allowsG i r b := by
  intro hp
  have h0 : allowsG r (fun _ => b, fun _ => false) := (hp _).2 rfl
  have h1 := (hp _).1 (hr i _ h0)
  rw [(a_turn_at_a_member_turns_that_member_over_and_no_other i _).1] at h1
  cases b <;> exact Bool.noConfusion h1

/-- 5. Where every kept record is kept by every turn and some state is allowed, every member and every
link is raw. -/
theorem where_every_kept_record_is_unseen_by_local_turns_every_member_and_link_is_raw (K : Finset GRec)
    (hK : ∀ r ∈ K, UnseenByLocalTurns r) (hne : (allowed allowsG K).Nonempty) :
    (∀ i, NoSide memberSide allowsG K i) ∧ ∀ k, NoSide linkValue allowsG K k := by
  have hkeep : ∀ (i : Fin 3) (x : GS), x ∈ allowed allowsG K → localTurn i x ∈ allowed allowsG K :=
    fun i x hx r hr => hK r hr i x (hx r hr)
  exact ⟨fun i => a_turn_over_that_every_kept_record_allows_leaves_the_member_raw memberSide allowsG K i
      (localTurn i) (hkeep i) (fun x => (a_turn_at_a_member_turns_that_member_over_and_no_other i x).1) hne,
    fun k => a_turn_over_that_every_kept_record_allows_leaves_the_member_raw linkValue allowsG K k
      (localTurn k) (hkeep k) (fun x => a_turn_at_a_member_turns_its_own_link_over k x) hne⟩

/-- 6. The three strings add up to the loop. -/
theorem the_three_strings_add_up_to_the_loop (x : GS) :
    xor (xor (string 0 x) (string 1 x)) (string 2 x) = loop x := by
  obtain ⟨s, l⟩ := x
  simp only [string, loop]
  show xor (xor (xor (xor (s 0) (l 0)) (s 1)) (xor (xor (s 1) (l 1)) (s 2)))
      (xor (xor (s 2) (l 2)) (s 0)) = xor (xor (l 0) (l 1)) (l 2)
  generalize s 0 = a; generalize s 1 = b; generalize s 2 = c
  generalize l 0 = d; generalize l 1 = e; generalize l 2 = f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

/-- 7. The loop held by its record is joint by the tie over the links, with every member raw. -/
theorem the_loop_held_is_joint_by_the_tie_over_the_links_with_every_member_raw (b : Bool) :
    JointByTheTie linkValue allowsG {.loopIs b} Finset.univ loop ∧
      ∀ i, NoSide memberSide allowsG {.loopIs b} i := by
  have hne : (allowed allowsG {.loopIs b}).Nonempty := by
    refine ⟨(fun _ => false, fun j => decide (j = 0) && b), fun r hr => ?_⟩
    rw [Finset.mem_singleton.mp hr]
    show loop _ = b
    cases b <;> decide
  have hK : ∀ r ∈ ({.loopIs b} : Finset GRec), UnseenByLocalTurns r := fun r hr => by
    rw [Finset.mem_singleton.mp hr]
    exact the_loop_and_the_strings_are_unseen_by_local_turns_and_a_side_is_seen.1 b
  obtain ⟨hm, hl⟩ := where_every_kept_record_is_unseen_by_local_turns_every_member_and_link_is_raw _ hK hne
  refine ⟨⟨fun x y h => ?_, ⟨(fun _ => false, fun _ => false), (fun _ => false, fun j => decide (j = 0)),
    by decide⟩, ⟨b, hne, fun x hx => hx _ (Finset.mem_singleton_self _)⟩, fun k _ => hl k⟩, hm⟩
  have h0 : x.2 0 = y.2 0 := h 0 (Finset.mem_univ _)
  have h1 : x.2 1 = y.2 1 := h 1 (Finset.mem_univ _)
  have h2 : x.2 2 = y.2 2 := h 2 (Finset.mem_univ _)
  show xor (xor (x.2 0) (x.2 1)) (x.2 2) = xor (xor (y.2 0) (y.2 1)) (y.2 2)
  rw [h0, h1, h2]

/-- 8. With the loop held odd, the three strings cannot all be held even; any two of them can. -/
theorem with_the_loop_odd_the_three_strings_cannot_all_be_held_even_and_any_two_can :
    allowed allowsG {.loopIs true, .stringIs 0 false, .stringIs 1 false, .stringIs 2 false} = ∅ ∧
      ∀ k : Fin 3, (allowed allowsG
        (({.loopIs true, .stringIs 0 false, .stringIs 1 false, .stringIs 2 false} : Finset GRec).erase
          (.stringIs k false))).Nonempty := by
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_, fun k => ?_⟩
  · have h0 : loop x = true := hx (.loopIs true) (by simp)
    have s0 : string 0 x = false := hx (.stringIs 0 false) (by simp)
    have s1 : string 1 x = false := hx (.stringIs 1 false) (by simp)
    have s2 : string 2 x = false := hx (.stringIs 2 false) (by simp)
    have := the_three_strings_add_up_to_the_loop x
    rw [s0, s1, s2, h0] at this
    exact Bool.noConfusion this
  · refine ⟨(fun _ => false, fun j => decide (j = k)), ?_⟩
    intro r hr
    revert r
    fin_cases k <;> decide

/-- 9. With the three strings held even, the loop is held even. -/
theorem with_the_three_strings_held_even_the_loop_is_held_even :
    ReadingHeld allowsG {.stringIs 0 false, .stringIs 1 false, .stringIs 2 false} loop false := by
  refine ⟨⟨(fun _ => false, fun _ => false), fun r hr => ?_⟩, fun x hx => ?_⟩
  · revert r
    decide
  have s0 : string 0 x = false := hx (.stringIs 0 false) (by simp)
  have s1 : string 1 x = false := hx (.stringIs 1 false) (by simp)
  have s2 : string 2 x = false := hx (.stringIs 2 false) (by simp)
  rw [← the_three_strings_add_up_to_the_loop, s0, s1, s2]
  rfl

end APFB06.ByTheTie.Ring
