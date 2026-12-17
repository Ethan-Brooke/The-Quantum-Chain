/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-15; not gated, not reviewed)
name: APFSib_E4_is_two_memories_and_four_gates_an_up_knock_copies_A_into_B_straight_a_down_knock_copies_B_into_A_crossed_so_four_knocks_bring_it_home
title: E4 is two memories and four gates: an up-knock copies memory A into memory B straight, a down-knock copies B
 into A crossed, so four knocks bring it home
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-15 23:36 Pacific: "lets formalize these parts: Two memories, copied straight up
 and crossed down ...".
status: PROVED (standard axioms).
statement: in words. Memory A is marks 2 and 3; memory B is marks 6 and 7; the gates are marks 0, 1, 4 and 5.
 1. The drive slots: of E4's sixteen slots, the input is held by marks 0 and 4 and by no other.
 2. The two memories hold each other: 2 holds 3 and 3 holds 2; 6 holds 7 and 7 holds 6.
 3. At every held state each memory is one bit: 2 is the opposite of 3, and 6 the opposite of 7.
 4. The gates at rest: 4 is marked exactly when the input is unmarked and 7 is marked; 0, when the input is unmarked
    and 6 is; 5, when the input is marked and 2 is; 1, when the input is marked and 3 is.
 5. So each gate is marked at one held state of the four, and each memory mark at two.
 6. The knock runs along the wires: from held state c, crossing the input turns one mark at each of four steps, in the
    order knockOrder c; the first holds the input, and each after holds the one before. After four steps E4 rests at
    held state c + 1.
 7. An up-knock (from held states 0 and 2, the input crossed to marked) leaves A and writes B from A straight: 6 takes
    2, and 7 takes 3.
 8. A down-knock (from held states 1 and 3, the input crossed to unmarked) leaves B and writes A from B crossed: 2
    takes 7, and 3 takes 6.
 9. So E4's knock, read on its input and its two memories, is the memories' knock memKnock.
 10. After a first knock, two knocks of memKnock turn both memories over.
 11. After a first knock, four knocks of memKnock bring the input and both memories home.
 12. With the copy back straight (memKnockStraight), after the first knock the memories never change again.
 13. After a first knock, memKnock is i on the number the memories read; and at held state c that number is E4's held
     number, (1 + i) i^(c + 1).
note: What it shows. The ring's uneven marks are two kinds: four that hold each other in pairs and keep two bits, and
 four gates that join the input to one side of a memory (statements 2 to 5). The knock moves a bit from one memory to
 the other, straight one way and crossed the other (7 and 8), and the cross is what makes it go round: with both
 copies straight it stops after one knock (12). What it does not show. Why E4 is the ring (records 104, 201, 205,
 214 to 216 select it; not derived from raw form). Anything of a ring other than E4. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoMemoriesTheirKnockStraightUpAndCrossedDownAndRingsJoinedThroughTheirDriveSlotsInAChainAndATree
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false

namespace APFSib.TwoMemories

open APFSib.EightMarks APFSib.FifthRest APFSib.RingAsNumber

/-- **1.** The drive slots: the input is held by marks 0 and 4 and by no other. -/
theorem the_drive_slots_of_E4 : ∀ m : Fin 8, none ∈ e4Net m ↔ (m = 0 ∨ m = 4) := by
  decide

/-- **2.** The two memories hold each other. -/
theorem the_two_memories_hold_each_other :
    some 3 ∈ e4Net 2 ∧ some 2 ∈ e4Net 3 ∧ some 7 ∈ e4Net 6 ∧ some 6 ∈ e4Net 7 := by
  decide

/-- **3.** At every held state each memory is one bit. -/
theorem each_memory_is_one_bit_at_every_held_state (c : Fin 4) :
    e4HeldStates c 2 = !e4HeldStates c 3 ∧ e4HeldStates c 6 = !e4HeldStates c 7 := by
  revert c; decide

/-- **4.** The gates at rest. -/
theorem the_gates_at_rest (c : Fin 4) :
    e4HeldStates c 4 = (!inputAt c && e4HeldStates c 7) ∧
      e4HeldStates c 0 = (!inputAt c && e4HeldStates c 6) ∧
      e4HeldStates c 5 = (inputAt c && e4HeldStates c 2) ∧
      e4HeldStates c 1 = (inputAt c && e4HeldStates c 3) := by
  revert c; decide

/-- **5.** Each gate is marked at one held state, each memory mark at two. -/
theorem each_gate_at_one_held_state_each_memory_mark_at_two (m : Fin 8) :
    (Finset.univ.filter fun c : Fin 4 => e4HeldStates c m = true).card =
      if m = 0 ∨ m = 1 ∨ m = 4 ∨ m = 5 then 1 else 2 := by
  revert m; decide

/-- **6.** The knock runs along the wires, one mark at each step, and rests at the next held state. -/
theorem the_knock_runs_along_the_wires (c : Fin 4) :
    (∀ t : Fin 4, PointHolds e4Net (run e4Net (inputAt (c + 1)) (e4HeldStates c) t.val)
        (inputAt (c + 1)) (some (knockOrder c t))) ∧
      none ∈ e4Net (knockOrder c 0) ∧
      (∀ t : Fin 3, some (knockOrder c t.castSucc) ∈ e4Net (knockOrder c t.succ)) ∧
      run e4Net (inputAt (c + 1)) (e4HeldStates c) 4 = e4HeldStates (c + 1) ∧
      step e4Net (inputAt (c + 1)) (e4HeldStates (c + 1)) = e4HeldStates (c + 1) := by
  unfold PointHolds; revert c; decide

/-- **7.** An up-knock writes B from A straight and leaves A. -/
theorem an_up_knock_copies_A_into_B_straight (c : Fin 4) (hc : c.val % 2 = 0) :
    e4HeldStates (c + 1) 6 = e4HeldStates c 2 ∧ e4HeldStates (c + 1) 7 = e4HeldStates c 3 ∧
      e4HeldStates (c + 1) 2 = e4HeldStates c 2 ∧ e4HeldStates (c + 1) 3 = e4HeldStates c 3 := by
  revert c; decide

/-- **8.** A down-knock writes A from B crossed and leaves B. -/
theorem a_down_knock_copies_B_into_A_crossed (c : Fin 4) (hc : c.val % 2 = 1) :
    e4HeldStates (c + 1) 2 = e4HeldStates c 7 ∧ e4HeldStates (c + 1) 3 = e4HeldStates c 6 ∧
      e4HeldStates (c + 1) 6 = e4HeldStates c 6 ∧ e4HeldStates (c + 1) 7 = e4HeldStates c 7 := by
  revert c; decide

/-- **9.** E4's knock, read on its input and its two memories, is the memories' knock. -/
theorem E4s_knock_on_its_memories_is_memKnock (c : Fin 4) :
    run e4Net (inputAt (c + 1)) (e4HeldStates c) 4 = e4HeldStates (c + 1) ∧
      memOf (inputAt (c + 1)) (e4HeldStates (c + 1)) = memKnock (memOf (inputAt c) (e4HeldStates c)) := by
  revert c; decide

/-- **10.** After a first knock, two knocks turn both memories over. -/
theorem two_knocks_turn_both_memories_over (x : Bool × Bool × Bool) :
    (memKnock (memKnock (memKnock x))).1 = (memKnock x).1 ∧
      (memKnock (memKnock (memKnock x))).2.1 = !(memKnock x).2.1 ∧
      (memKnock (memKnock (memKnock x))).2.2 = !(memKnock x).2.2 := by
  revert x; decide

/-- **11.** After a first knock, four knocks bring the input and both memories home. -/
theorem four_knocks_bring_the_memories_home (x : Bool × Bool × Bool) :
    memKnock^[4] (memKnock x) = memKnock x := by
  revert x; decide

/-- **12.** With the copy back straight, after the first knock the memories never change. -/
theorem with_the_copy_back_straight_the_memories_never_move (x : Bool × Bool × Bool) (n : ℕ) :
    (memKnockStraight^[n] (memKnockStraight x)).2 = (memKnockStraight x).2 := by
  have key : ∀ y : Bool × Bool × Bool, y.2.1 = y.2.2 →
      (memKnockStraight y).2 = y.2 ∧ (memKnockStraight y).2.1 = (memKnockStraight y).2.2 := by
    decide
  have base : ∀ y : Bool × Bool × Bool, (memKnockStraight y).2.1 = (memKnockStraight y).2.2 := by
    decide
  have h : ∀ n : ℕ, (memKnockStraight^[n] (memKnockStraight x)).2 = (memKnockStraight x).2 ∧
      (memKnockStraight^[n] (memKnockStraight x)).2.1 = (memKnockStraight^[n] (memKnockStraight x)).2.2 := by
    intro n
    induction n with
    | zero => exact ⟨rfl, base x⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2⟩ := key _ ih.2
      exact ⟨h1.trans ih.1, h2⟩
  exact (h n).1

/-- **13a.** After a first knock, the memories' knock is i on the number they read. -/
theorem memKnock_is_i_on_the_memories_number (x : Bool × Bool × Bool) :
    memNumber (memKnock (memKnock x)) = numKnock (memNumber (memKnock x)) := by
  revert x; decide

/-- **13b.** At held state `c` the memories read E4's held number. -/
theorem the_memories_read_the_held_number (c : Fin 4) :
    memNumber (memOf (inputAt c) (e4HeldStates c)) = heldNumber c := by
  revert c; decide

end APFSib.TwoMemories
