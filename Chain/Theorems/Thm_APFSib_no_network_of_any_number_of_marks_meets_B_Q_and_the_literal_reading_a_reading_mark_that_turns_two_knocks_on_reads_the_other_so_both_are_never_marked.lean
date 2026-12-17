/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; not gated, not reviewed, not proposed for landing)
name: APFSib_no_network_of_any_number_of_marks_meets_B_Q_and_the_literal_reading_a_reading_mark_that_turns_two_knocks_on_reads_the_other_so_both_are_never_marked
title: No network of any number of marks meets B, Q and the literal reading: a reading mark that turns two knocks on
 must hold the other, and then the two are never marked together
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences are read from FOUNDATION_INPUTS 2026-12-13.1; none is used here.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 20:16 Pacific, "Do both" (a direction; not a ruling), on the builder's first
 question in his audit of record 201: does any network meet A, B, Q, C and the literal reading (two knocks on,
 the held state differs from the first only at the two reading marks). Used: this packet's first definition file.
status: PROVED (standard axioms or fewer). No definitions.
statement: in words. Any n, any network w, held states h (each held at its input), reading marks p and q.
 1. Under B and Q, the first and third held states differ at both reading marks, and some held state has both
    marked (two_knocks_turn_both_reading_marks_and_one_held_state_has_both_marked).
 2. If the first and third held states differ at no mark but p and q, and differ at p, then p holds q
    (a_reading_mark_that_turns_two_knocks_on_reads_the_other): the two states are held at the same input, so p's
    cross sees the same things but q; a mark that holds itself is never marked when held.
 3. So no network has four held states read by p and q in quarter turns and meets the literal reading
    (no_network_meets_the_held_states_B_Q_and_the_literal_reading): p holds q, so p is unmarked wherever q is
    marked, but some held state has both marked.
 4. Every network that halves and is read by two marks in quarter turns fails the literal reading
    (every_network_meeting_A_B_and_Q_fails_the_literal_reading); so none meets A, B, Q, C and it
    (no_network_meets_A_B_Q_C_and_the_literal_reading). Neither C nor S nor the knocks are used: the held states,
    B and Q do it.
note: So the builder's question (a) has the answer no, for every number of marks. What the literal reading asks
 cannot be had; record 201's renaming reading (S) is what is left, and E4 meets it (e4_meets_all). No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_NetworksOfMarksWhatTheChainAsksOfARingAndTheCountsTwoKnocksOn

set_option autoImplicit false

namespace APFSib.EightMarks

/-- 1. Under B and Q, two knocks on turn both reading marks, and some held state has both reading marks marked. -/
theorem two_knocks_turn_both_reading_marks_and_one_held_state_has_both_marked {n : ℕ} (h : Fin 4 → Fin n → Bool)
    (p q : Fin n) (hB : ReadByTwo h p q) (hQ : QuarterTurns h p q) :
    h 2 p ≠ h 0 p ∧ (∃ c, h c p = true ∧ h c q = true) := by
  obtain ⟨-, hB⟩ := hB
  have b01 := hB 0 1 (by decide); have b02 := hB 0 2 (by decide); have b03 := hB 0 3 (by decide)
  have b12 := hB 1 2 (by decide); have b13 := hB 1 3 (by decide); have b23 := hB 2 3 (by decide)
  have q0 := hQ 0; have q1 := hQ 1; have q2 := hQ 2; have q3 := hQ 3
  simp only [show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl, show (2 : Fin 4) + 1 = 3 from rfl,
    show (3 : Fin 4) + 1 = 0 from rfl] at q0 q1 q2 q3
  constructor
  · revert b01 b02 b03 b12 b13 b23 q0 q1 q2 q3
    cases h 0 p <;> cases h 0 q <;> cases h 1 p <;> cases h 1 q <;> cases h 2 p <;> cases h 2 q <;>
      cases h 3 p <;> cases h 3 q <;> simp
  · revert b01 b02 b03 b12 b13 b23 q0 q1 q2 q3
    cases e0 : h 0 p <;> cases f0 : h 0 q <;> cases e1 : h 1 p <;> cases f1 : h 1 q <;> cases e2 : h 2 p <;>
      cases f2 : h 2 q <;> cases e3 : h 3 p <;> cases f3 : h 3 q <;> simp <;>
      first
      | exact ⟨0, e0, f0⟩ | exact ⟨1, e1, f1⟩ | exact ⟨2, e2, f2⟩ | exact ⟨3, e3, f3⟩

/-- 2. A reading mark whose value differs at the first and third held states (held at one input) holds the other
reading mark, if the two states differ at no other mark. -/
theorem a_reading_mark_that_turns_two_knocks_on_reads_the_other {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool)
    (p q : Fin n) (hfix : ∀ c, step w (inputAt c) (h c) = h c)
    (hL : ∀ i, i ≠ p → i ≠ q → h 2 i = h 0 i) (hp : h 2 p ≠ h 0 p) : some q ∈ w p := by
  by_contra hq
  have f0 := congrFun (hfix 0) p
  have f2 := congrFun (hfix 2) p
  simp only [step, cross] at f0 f2
  have i02 : inputAt 2 = inputAt 0 := rfl
  by_cases hpp : some p ∈ w p
  · -- a mark that reads itself is never marked at a held state
    have z0 : h 0 p = false := by
      rcases e : h 0 p with _ | _
      · rfl
      · have := f0; rw [e] at this
        have := of_decide_eq_true this (some p) hpp
        simp [valueOf, e] at this
    have z2 : h 2 p = false := by
      rcases e : h 2 p with _ | _
      · rfl
      · have := f2; rw [e] at this
        have := of_decide_eq_true this (some p) hpp
        simp [valueOf, e] at this
    exact hp (z2.trans z0.symm)
  · apply hp
    rw [← f0, ← f2, i02]
    congr 1
    apply propext
    constructor
    · intro hall s hs
      have := hall s hs
      rcases s with _ | i
      · simpa [valueOf] using this
      · have hip : i ≠ p := fun e => hpp (e ▸ hs)
        have hiq : i ≠ q := fun e => hq (e ▸ hs)
        simpa [valueOf, hL i hip hiq] using this
    · intro hall s hs
      have := hall s hs
      rcases s with _ | i
      · simpa [valueOf] using this
      · have hip : i ≠ p := fun e => hpp (e ▸ hs)
        have hiq : i ≠ q := fun e => hq (e ▸ hs)
        simpa [valueOf, hL i hip hiq] using this

/-- 3. No network of any number of marks has four held states read by two marks in quarter turns and meets the
literal reading (two knocks on from the first held state, the held state differs from it only at the two reading
marks). The reading mark that turns would have to read the other, and then no held state could have both marked;
but B and Q need one that has. -/
theorem no_network_meets_the_held_states_B_Q_and_the_literal_reading {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool)
    (p q : Fin n) (hfix : ∀ c, step w (inputAt c) (h c) = h c) (hB : ReadByTwo h p q) (hQ : QuarterTurns h p q)
    (hL0 : ∀ i, i ≠ p → i ≠ q → h 2 i = h 0 i) : False := by
  obtain ⟨hp2, c, hcp, hcq⟩ := two_knocks_turn_both_reading_marks_and_one_held_state_has_both_marked h p q hB hQ
  have qp : some q ∈ w p := a_reading_mark_that_turns_two_knocks_on_reads_the_other w h p q hfix hL0 hp2
  have f := congrFun (hfix c) p
  simp only [step, cross] at f
  rw [hcp] at f
  have := of_decide_eq_true f (some q) qp
  simp [valueOf, hcq] at this

/-- 4. So every network that halves and is read by two marks in quarter turns fails the literal reading, C or no
C, S or no S, E4 among them; no network meets A, B, Q, C and the literal reading. -/
theorem every_network_meeting_A_B_and_Q_fails_the_literal_reading {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool)
    (p q : Fin n) (hA : Halves w h) (hB : ReadByTwo h p q) (hQ : QuarterTurns h p q) :
    ¬ ∀ i, i ≠ p → i ≠ q → h 2 i = h 0 i :=
  fun hL => no_network_meets_the_held_states_B_Q_and_the_literal_reading w h p q hA.1 hB hQ hL

/-- 4. No network of any number of marks meets A, B, Q, C and the literal reading. -/
theorem no_network_meets_A_B_Q_C_and_the_literal_reading {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool)
    (p q : Fin n) (hA : Halves w h) (hB : ReadByTwo h p q) (hQ : QuarterTurns h p q)
    (_hC : OneAtATime w h) (hL : ∀ i, i ≠ p → i ≠ q → h 2 i = h 0 i) : False :=
  every_network_meeting_A_B_and_Q_fails_the_literal_reading w h p q hA hB hQ hL

end APFSib.EightMarks
