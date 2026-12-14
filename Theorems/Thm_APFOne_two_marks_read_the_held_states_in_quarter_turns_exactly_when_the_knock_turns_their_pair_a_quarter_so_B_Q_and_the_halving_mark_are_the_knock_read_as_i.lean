/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-13, pass 698; research, record 196)
name: APFOne_two_marks_read_the_held_states_in_quarter_turns_exactly_when_the_knock_turns_their_pair_a_quarter_so_B_Q_and_the_halving_mark_are_the_knock_read_as_i
title: Two marks read a ring's four held states in quarter turns exactly when each knock turns their pair a quarter,
 one way or the other; the two ways are the two orders of the outputs; and the quarter turn gives the mark that changes
 at every second knock. So B, Q and A's third clause are the knock read as i on the ring's two outputs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-13 19:02 Pacific: "Yes - let's get the other conditions into lean also,
 and audit the reading", on Sib 424's conditions A, B, Q and C beside S (record 201). Built on Sib's definitions of
 rows 1527 and 1533 to 1538 (the networks of marks and the conditions).
status: PROVED (standard axioms).
statement: in words. A network's four held states h 0 to h 3 (Sib's model); two marks p and q; their pair at held
 state c is (h c p, h c q). A quarter turn of a pair is (a, b) to (b, not a) or (a, b) to (not b, a).
 1. On any four pairs: all four different and at most one coordinate changing at each knock, exactly when every knock
    turns the pair a quarter, the same way each time.
 2. So for any network: two marks read the four held states (B) in quarter turns (Q) exactly when every knock turns
    their pair a quarter, one way at every knock. That the two marks differ follows from the quarter turn.
 3. The two ways are the two orders of the outputs: a quarter turn one way of (p, q) is a quarter turn the other way
    of (q, p).
 4. Under B and Q, two knocks turn both reading marks over, so p changes at every second knock: A's third clause.
 5. So a network whose four states are held at their inputs and whose knocks run each to the next (A's first two
    clauses) halves as soon as two of its marks read it in quarter turns.
note: Statements 1 to 5 put B, Q and A's third clause into one condition, the chain's own reading: the ring's two
 outputs read the knock as a quarter turn, i (rows 415 and 416, record 180), the way round fixed by the order in which
 the occupant reads its outputs (FOUNDATION_INPUTS 2026-12-13.1). A's first two clauses are what "held" and "a knock"
 mean in Sib's model: held states fixed at their inputs ("Every ring at a place is held"), and a knock the input
 crossed and run until the next is reached. C is not touched here. Research row: not an installed count change (record
 196). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_NetworksOfMarksWhatTheChainAsksOfARingAndTheCountsTwoKnocksOn
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false

open APFSib.EightMarks

namespace APFOne.TheRingsConditions

/-- 1. On four pairs: all different, one coordinate at a time, exactly when a quarter turn the same way each time. -/
theorem four_pairs_all_different_one_coordinate_at_a_time_iff_a_quarter_turn_one_way (x : Fin 4 → Bool × Bool) :
    ((∀ c d : Fin 4, c ≠ d → x c ≠ x d) ∧ ∀ c : Fin 4, (x (c + 1)).1 = (x c).1 ∨ (x (c + 1)).2 = (x c).2) ↔
      ((∀ c : Fin 4, (x (c + 1)).1 = (x c).2 ∧ (x (c + 1)).2 = !(x c).1) ∨
        ∀ c : Fin 4, (x (c + 1)).1 = !(x c).2 ∧ (x (c + 1)).2 = (x c).1) := by
  revert x
  decide +kernel

/-- 4 (on pairs). Under the quarter turn, two knocks turn both coordinates over. -/
theorem two_quarter_turns_turn_both_over (x : Fin 4 → Bool × Bool)
    (hx : (∀ c : Fin 4, (x (c + 1)).1 = (x c).2 ∧ (x (c + 1)).2 = !(x c).1) ∨
      ∀ c : Fin 4, (x (c + 1)).1 = !(x c).2 ∧ (x (c + 1)).2 = (x c).1) :
    ∀ c : Fin 4, (x (c + 2)).1 = !(x c).1 ∧ (x (c + 2)).2 = !(x c).2 := by
  revert x
  decide +kernel

/-- 2. Two marks read the held states in quarter turns exactly when every knock turns their pair a quarter, one way. -/
theorem two_marks_read_in_quarter_turns_iff_the_knock_turns_their_pair_a_quarter {n : ℕ}
    (h : Fin 4 → Fin n → Bool) (p q : Fin n) :
    (ReadByTwo h p q ∧ QuarterTurns h p q) ↔
      ((∀ c : Fin 4, h (c + 1) p = h c q ∧ h (c + 1) q = !(h c p)) ∨
        ∀ c : Fin 4, h (c + 1) p = !(h c q) ∧ h (c + 1) q = h c p) := by
  have core := four_pairs_all_different_one_coordinate_at_a_time_iff_a_quarter_turn_one_way
    (fun c => (h c p, h c q))
  simp only at core
  constructor
  · rintro ⟨⟨_, hB⟩, hQ⟩
    exact core.1 ⟨hB, hQ⟩
  · intro hr
    have hpq : p ≠ q := by
      rintro rfl
      rcases hr with hr | hr
      · have e := hr 0
        cases hv : h 0 p <;> simp [hv] at e
      · have e := hr 0
        cases hv : h 0 p <;> simp [hv] at e
    obtain ⟨hB, hQ⟩ := core.2 hr
    exact ⟨⟨hpq, hB⟩, hQ⟩

/-- 3. The two ways are the two orders of the outputs. -/
theorem a_quarter_turn_one_way_of_p_and_q_is_the_other_way_of_q_and_p {n : ℕ} (h : Fin 4 → Fin n → Bool)
    (p q : Fin n) :
    (∀ c : Fin 4, h (c + 1) p = h c q ∧ h (c + 1) q = !(h c p)) ↔
      ∀ c : Fin 4, h (c + 1) q = !(h c p) ∧ h (c + 1) p = h c q := by
  constructor <;> intro hc c <;> exact ⟨(hc c).2, (hc c).1⟩

/-- 4. Under B and Q, the first reading mark changes at every second knock: A's third clause. -/
theorem read_in_quarter_turns_the_first_reading_mark_changes_at_every_second_knock {n : ℕ}
    (h : Fin 4 → Fin n → Bool) (p q : Fin n) (hB : ReadByTwo h p q) (hQ : QuarterTurns h p q) :
    h 2 p ≠ h 0 p ∧ h 3 p ≠ h 1 p := by
  have hr := (two_marks_read_in_quarter_turns_iff_the_knock_turns_their_pair_a_quarter h p q).1 ⟨hB, hQ⟩
  have h2 := two_quarter_turns_turn_both_over (fun c => (h c p, h c q)) hr
  have e0 := (h2 0).1
  have e1 := (h2 1).1
  simp only at e0 e1
  refine ⟨?_, ?_⟩
  · rw [show (2 : Fin 4) = 0 + 2 from rfl, e0]
    cases h 0 p <;> simp
  · rw [show (3 : Fin 4) = 1 + 2 from rfl, e1]
    cases h 1 p <;> simp

/-- 5. Held states and knocks, with two marks reading in quarter turns, halve. -/
theorem held_states_and_knocks_read_in_quarter_turns_halve {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool)
    (p q : Fin n) (held : ∀ c, step w (inputAt c) (h c) = h c)
    (knock : ∀ c, ∃ T, run w (inputAt (c + 1)) (h c) T = h (c + 1))
    (hB : ReadByTwo h p q) (hQ : QuarterTurns h p q) : Halves w h :=
  ⟨held, knock, p, read_in_quarter_turns_the_first_reading_mark_changes_at_every_second_knock h p q hB hQ⟩

/-- 2 and 5 together: a network read by two marks whose pair each knock turns a quarter, one way, at held states
and knocks, halves and is read in quarter turns. -/
theorem the_knock_read_as_a_quarter_turn_on_two_marks_gives_A_B_and_Q {n : ℕ} (w : Net n)
    (h : Fin 4 → Fin n → Bool) (p q : Fin n) (held : ∀ c, step w (inputAt c) (h c) = h c)
    (knock : ∀ c, ∃ T, run w (inputAt (c + 1)) (h c) T = h (c + 1))
    (turn : (∀ c : Fin 4, h (c + 1) p = h c q ∧ h (c + 1) q = !(h c p)) ∨
      ∀ c : Fin 4, h (c + 1) p = !(h c q) ∧ h (c + 1) q = h c p) :
    Halves w h ∧ ReadByTwo h p q ∧ QuarterTurns h p q := by
  obtain ⟨hB, hQ⟩ := (two_marks_read_in_quarter_turns_iff_the_knock_turns_their_pair_a_quarter h p q).2 turn
  exact ⟨held_states_and_knocks_read_in_quarter_turns_halve w h p q held knock hB hQ, hB, hQ⟩

end APFOne.TheRingsConditions
