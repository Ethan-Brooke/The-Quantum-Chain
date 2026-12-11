/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-06; not gated, not reviewed)
name: APFSib_the_turns_of_a_knock_come_in_one_forced_order_and_between_two_rings_side_by_side_no_order_is_fixed_every_run_keeps_each_rings_own_order_and_all_runs_end_alike
title: The turns of a knock come in one forced order. Between two rings side by side no order is fixed:
 a turn of one and a turn of the other may come either way round or together, every run keeps each ring's
 own order, and all runs end alike
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-06 08:15 Pacific: "I think you have just
 articulated the seed of time"; and 08:20: "Do it then index", to this seat's offer to type one statement:
 the turns of a knock are in one forced order, and the knocks of two circuits in none. Directions; not
 rulings.
 ON FILE, and read first. FOUNDATION_INPUTS revision 2026-11-28.1, the basement block, under what is not
 asserted: "That the step of re-entry is time." The ruling record of 26 November 20:39: not a ruling on
 time. Nothing here asserts otherwise, and no wording for the inputs is proposed.
 ON FILE, imported and not changed. This seat's file of this morning, row 451 (APFSib.E4AsWritten): from a
 settled state with the input crossed exactly one marker is unsettled at each of four stages; where exactly
 one is unsettled every move in any order is the step; every run in any order is the step's own run of at
 most four moves; a run can stop only after four. The builder's file of 25 November (APFPaper5.K1): a
 settled state at each input is one of two.
 ON FILE, named and not repeated. The builder's file on two modulators in one context, parts 1 to 3: each
 ring step runs its own part and leaves the other; the two knocks can be taken in either order. That is of
 whole knocks by the step all at once.
 Searched for and not found on file: which markers turn in a knock and that they are four different ones;
 two rings turn by turn in any order.
status: PROVED, of the archive's eightStep, row 451's TurnsSome and this seat's TurnsSomeOfTwo.
statement: in words. A marker is unsettled where the step would turn it. A stage of a knock is the state
 after none, one, two or three of its turns.
 1. IN A KNOCK FOUR DIFFERENT MARKERS TURN, EACH UNSETTLED ONLY AT ITS OWN STAGE.
 2. EVERY RUN IN ANY ORDER TURNS THEM IN THAT ORDER: its move from each stage changes that stage's marker
    and no other.
 3. From any stage of a knock a move in any order goes to the next stage, and from the fourth there is
    none.
 4. A TURN OF ONE RING AND A TURN OF THE OTHER MAY COME IN EITHER ORDER OR TOGETHER, AND COME TO ONE STATE.
 5. At the start of two knocks side by side either ring may turn first, or both together.
 6. EVERY RUN OF TWO KNOCKS SIDE BY SIDE KEEPS EACH RING'S OWN ORDER, HAS EIGHT MOVES AT MOST, AND WHERE
    IT CAN GO NO FURTHER BOTH KNOCKS ARE DONE.
 7. One whole knock may be done before the other begins, either way round.
note: What it shows. Inside one ring, between held states, the marks fix a before and an after: four turns,
 each of which is what opens the next, and no order of settling can change it. Between two rings that do
 not read each other the marks fix none: any turn of one may come before, after or with any turn of the
 other, and nothing that follows tells which. So the marks give an order with no clock, and it is an order
 along each ring and not across rings. WHAT IT DOES NOT SHOW. That this order is time: the inputs file does
 not assert it and this file does not. A duration: nothing says how long a turn takes, or that turns take
 alike. An arrow: four knocks bring a ring back to where it was; the arrow on file comes from kept records.
 Rings that do read each other, or a ring and the place whose mark feeds it. Anything from states that are
 not settled. That a held state of the inputs' contexts is this circuit. No lane. No claim that the transfer
 is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_OneMoveInAnyOrderOfTwoRingsSideBySideNeitherReadingTheOther
import Theorems.Thm_APFSib_eightStep_is_E4_of_Laws_of_Form_as_written_cross_by_cross_and_from_a_settled_state_with_the_input_crossed_one_marker_at_a_time_is_unsettled_so_the_knock_needs_no_clock
import Mathlib.Logic.Relation

set_option autoImplicit false

namespace APFSib.OrderWithNoClock

open LawsOfForm
open APFPaper5.K1
open APFSib.E4AsWritten
open APFSib.TwoRings

/-- **1. In a knock four different markers turn, each unsettled only at its own stage.** -/
theorem in_a_knock_four_different_markers_turn_each_unsettled_only_at_its_own_stage (a : Bool)
    (s : Fin 8 → Bool) (hs : eightStep (!a) s = s) :
    ∃ m : Fin 4 → Fin 8, Function.Injective m ∧ ∀ (k : Fin 4) (i : Fin 8),
      eightStep a (settle eightStep a k s) i ≠ settle eightStep a k s i ↔ i = m k := by
  cases a
  · rcases settled_at_marked_input_is_one_of_two s hs with rfl | rfl
    · exact ⟨![0, 2, 3, 5], by decide, by decide⟩
    · exact ⟨![4, 3, 2, 1], by decide, by decide⟩
  · rcases settled_at_unmarked_input_is_one_of_two s hs with rfl | rfl
    · exact ⟨![4, 5, 7, 6], by decide, by decide⟩
    · exact ⟨![0, 1, 6, 7], by decide, by decide⟩

/-- **2. Every run in any order turns them in that order.** The move from each stage changes that stage's
marker and no other. -/
theorem every_run_in_any_order_turns_the_four_markers_of_a_knock_in_one_order (a : Bool)
    (s : Fin 8 → Bool) (hs : eightStep (!a) s = s) :
    ∃ m : Fin 4 → Fin 8, Function.Injective m ∧
      ∀ (r : Nat → Fin 8 → Bool) (n : Nat), r 0 = s →
        (∀ j, j < n → TurnsSome a (r j) (r (j + 1))) →
        ∀ (k : Fin 4), (k : Nat) < n → ∀ i : Fin 8, r ((k : Nat) + 1) i ≠ r k i ↔ i = m k := by
  obtain ⟨m, hinj, hm⟩ :=
    in_a_knock_four_different_markers_turn_each_unsettled_only_at_its_own_stage a s hs
  refine ⟨m, hinj, fun r n h0 hr k hk i => ?_⟩
  obtain ⟨_, hrun⟩ :=
    every_run_in_any_order_from_a_settled_state_with_the_input_crossed_is_the_steps_own_run_of_at_most_four_moves
      a s hs r n h0 hr
  rw [hrun ((k : Nat) + 1) (by omega), hrun (k : Nat) (by omega)]
  exact hm k i

/-- **3. From any stage of a knock a move in any order goes to the next stage, and from the fourth there is
none.** -/
theorem from_each_stage_of_a_knock_a_move_goes_to_the_next_stage_and_from_the_fourth_there_is_none
    (a : Bool) (s : Fin 8 → Bool) (hs : eightStep (!a) s = s) (p : Nat) (hp : p ≤ 4)
    (x : Fin 8 → Bool) (hx : TurnsSome a (settle eightStep a p s) x) :
    p < 4 ∧ x = settle eightStep a (p + 1) s := by
  by_cases h4 : p < 4
  · exact ⟨h4, (where_exactly_one_marker_is_unsettled_every_move_in_any_order_is_the_step a _
      (from_a_settled_state_with_the_input_crossed_exactly_one_marker_is_unsettled_at_each_of_four_stages
        a s hs p h4) x).mp hx⟩
  · have hp4 : p = 4 := by omega
    subst hp4
    exact absurd hx ((a_run_in_any_order_can_stop_only_after_four_moves a s hs).2 x)

/-- **4. A turn of one ring and a turn of the other may come in either order or together, and come to one
state.** Five moves of the pair: the first ring's and then the second's; the second's and then the first's;
and both at once. Said of any moves of the two rings, not only those of a knock. -/
theorem a_move_of_one_ring_and_a_move_of_the_other_come_in_either_order_or_together_to_one_state
    (a b : Bool) (s s' t t' : Fin 8 → Bool) (h1 : TurnsSome a s s') (h2 : TurnsSome b t t') :
    TurnsSomeOfTwo a b (s, t) (s', t) ∧ TurnsSomeOfTwo a b (s', t) (s', t') ∧
      TurnsSomeOfTwo a b (s, t) (s, t') ∧ TurnsSomeOfTwo a b (s, t') (s', t') ∧
      TurnsSomeOfTwo a b (s, t) (s', t') :=
  ⟨⟨fun h => h1.1 (congrArg Prod.fst h), h1.2, fun _ => Or.inl rfl⟩,
   ⟨fun h => h2.1 (congrArg Prod.snd h), fun _ => Or.inl rfl, h2.2⟩,
   ⟨fun h => h2.1 (congrArg Prod.snd h), fun _ => Or.inl rfl, h2.2⟩,
   ⟨fun h => h1.1 (congrArg Prod.fst h), h1.2, fun _ => Or.inl rfl⟩,
   ⟨fun h => h1.1 (congrArg Prod.fst h), h1.2, h2.2⟩⟩

/-- **5. At the start of two knocks side by side either ring may turn first, or both together.** -/
theorem at_the_start_of_two_knocks_side_by_side_either_ring_may_turn_first_or_both_together
    (a b : Bool) (s t : Fin 8 → Bool) (hs : eightStep (!a) s = s) (ht : eightStep (!b) t = t) :
    TurnsSomeOfTwo a b (s, t) (eightStep a s, t) ∧
      TurnsSomeOfTwo a b (eightStep a s, t) (eightStep a s, eightStep b t) ∧
      TurnsSomeOfTwo a b (s, t) (s, eightStep b t) ∧
      TurnsSomeOfTwo a b (s, eightStep b t) (eightStep a s, eightStep b t) ∧
      TurnsSomeOfTwo a b (s, t) (eightStep a s, eightStep b t) :=
  a_move_of_one_ring_and_a_move_of_the_other_come_in_either_order_or_together_to_one_state a b s
    (eightStep a s) t (eightStep b t)
    ((a_run_in_any_order_can_stop_only_after_four_moves a s hs).1 0 (by omega))
    ((a_run_in_any_order_can_stop_only_after_four_moves b t ht).1 0 (by omega))

/-- **6. Every run of two knocks side by side keeps each ring's own order, has eight moves at most, and
where it can go no further both knocks are done.** Each state of the run is a stage of the first ring's
knock beside a stage of the second's, and the two stage numbers together are at least the number of moves
made. -/
theorem every_run_of_two_knocks_side_by_side_keeps_each_rings_own_order_and_all_runs_end_alike
    (a b : Bool) (s t : Fin 8 → Bool) (hs : eightStep (!a) s = s) (ht : eightStep (!b) t = t)
    (R : Nat → (Fin 8 → Bool) × (Fin 8 → Bool)) (n : Nat) (h0 : R 0 = (s, t))
    (hR : ∀ j, j < n → TurnsSomeOfTwo a b (R j) (R (j + 1))) :
    n ≤ 8 ∧
      (∀ j, j ≤ n → ∃ p q, p ≤ 4 ∧ q ≤ 4 ∧ j ≤ p + q ∧
        R j = (settle eightStep a p s, settle eightStep b q t)) ∧
      ((∀ z, ¬ TurnsSomeOfTwo a b (R n) z) →
        R n = (settle eightStep a 4 s, settle eightStep b 4 t)) := by
  have key : ∀ j, j ≤ n → ∃ p q, p ≤ 4 ∧ q ≤ 4 ∧ j ≤ p + q ∧
      R j = (settle eightStep a p s, settle eightStep b q t) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨0, 0, by omega, by omega, by omega, h0⟩
    | succ j ih =>
      intro hjn
      obtain ⟨p, q, hp, hq, hj, hRj⟩ := ih (by omega)
      have hmove := hR j (by omega)
      rw [hRj] at hmove
      obtain ⟨hne, hall1, hall2⟩ := hmove
      by_cases hx : (R (j + 1)).1 = settle eightStep a p s
      · by_cases hy : (R (j + 1)).2 = settle eightStep b q t
        · exact absurd (Prod.ext hx hy) hne
        · obtain ⟨hq4, hy'⟩ :=
            from_each_stage_of_a_knock_a_move_goes_to_the_next_stage_and_from_the_fourth_there_is_none
              b t ht q hq _ ⟨hy, hall2⟩
          exact ⟨p, q + 1, hp, by omega, by omega, Prod.ext hx hy'⟩
      · obtain ⟨hp4, hx'⟩ :=
          from_each_stage_of_a_knock_a_move_goes_to_the_next_stage_and_from_the_fourth_there_is_none
            a s hs p hp _ ⟨hx, hall1⟩
        by_cases hy : (R (j + 1)).2 = settle eightStep b q t
        · exact ⟨p + 1, q, by omega, hq, by omega, Prod.ext hx' hy⟩
        · obtain ⟨hq4, hy'⟩ :=
            from_each_stage_of_a_knock_a_move_goes_to_the_next_stage_and_from_the_fourth_there_is_none
              b t ht q hq _ ⟨hy, hall2⟩
          exact ⟨p + 1, q + 1, by omega, by omega, by omega, Prod.ext hx' hy'⟩
  refine ⟨?_, key, fun hstop => ?_⟩
  · obtain ⟨p, q, hp, hq, hj, _⟩ := key n (le_refl n)
    omega
  · obtain ⟨p, q, hp, hq, _, hRn⟩ := key n (le_refl n)
    rw [hRn] at hstop
    have hp4 : p = 4 := by
      by_contra hcon
      have hmv := (a_run_in_any_order_can_stop_only_after_four_moves a s hs).1 p (by omega)
      exact hstop (settle eightStep a (p + 1) s, settle eightStep b q t)
        ⟨fun h => hmv.1 (congrArg Prod.fst h), hmv.2, fun _ => Or.inl rfl⟩
    have hq4 : q = 4 := by
      by_contra hcon
      have hmv := (a_run_in_any_order_can_stop_only_after_four_moves b t ht).1 q (by omega)
      exact hstop (settle eightStep a p s, settle eightStep b (q + 1) t)
        ⟨fun h => hmv.1 (congrArg Prod.snd h), fun _ => Or.inl rfl, hmv.2⟩
    rw [hRn, hp4, hq4]

/-- **7. One whole knock may be done before the other begins, either way round.** From the start, moves of
the pair reach the state with the first ring's knock done and the second's not begun, and the state with the
second's done and the first's not begun; and from each of those, the state with both done. -/
theorem one_whole_knock_may_be_done_before_the_other_begins_either_way_round
    (a b : Bool) (s t : Fin 8 → Bool) (hs : eightStep (!a) s = s) (ht : eightStep (!b) t = t) :
    Relation.ReflTransGen (TurnsSomeOfTwo a b) (s, t) (settle eightStep a 4 s, t) ∧
      Relation.ReflTransGen (TurnsSomeOfTwo a b) (settle eightStep a 4 s, t)
        (settle eightStep a 4 s, settle eightStep b 4 t) ∧
      Relation.ReflTransGen (TurnsSomeOfTwo a b) (s, t) (s, settle eightStep b 4 t) ∧
      Relation.ReflTransGen (TurnsSomeOfTwo a b) (s, settle eightStep b 4 t)
        (settle eightStep a 4 s, settle eightStep b 4 t) := by
  have first : ∀ (y : Fin 8 → Bool) (k : Nat), k ≤ 4 →
      Relation.ReflTransGen (TurnsSomeOfTwo a b) (s, y) (settle eightStep a k s, y) := by
    intro y k
    induction k with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      have hmv := (a_run_in_any_order_can_stop_only_after_four_moves a s hs).1 k (by omega)
      exact Relation.ReflTransGen.tail (ih (by omega))
        ⟨fun h => hmv.1 (congrArg Prod.fst h), hmv.2, fun _ => Or.inl rfl⟩
  have second : ∀ (x : Fin 8 → Bool) (k : Nat), k ≤ 4 →
      Relation.ReflTransGen (TurnsSomeOfTwo a b) (x, t) (x, settle eightStep b k t) := by
    intro x k
    induction k with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      have hmv := (a_run_in_any_order_can_stop_only_after_four_moves b t ht).1 k (by omega)
      exact Relation.ReflTransGen.tail (ih (by omega))
        ⟨fun h => hmv.1 (congrArg Prod.snd h), fun _ => Or.inl rfl, hmv.2⟩
  exact ⟨first t 4 (le_refl 4), second _ 4 (le_refl 4), second s 4 (le_refl 4),
    first _ 4 (le_refl 4)⟩

end APFSib.OrderWithNoClock
