/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-04; not gated, not reviewed)
name: APFSib_the_strip_where_a_step_keeps_every_record_crosses_a_side_and_done_twice_turns_a_sign_the_records_allow_four_states_and_a_tied_walk_its_mirrors_and_its_reverse_are_such_a_ring
title: The strip, in one statement. Where a step keeps every record, crosses a side, and done twice turns a
 sign, the records allow four different states at every state; the side is back after two steps and the sign
 only after four; no reading the step keeps tells a state from itself with the sign turned. And a tied walk,
 its two mirrors and its reverse are such four, going round by the modulator's law on the signs of the two
 differences
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-04 15:31 Pacific: "lets take a look at this - Your 16 November picture
 that raw form is a superposition of the mark, not one state. It was recorded narrowly, not as an input. - l
 would like to see the mobious strip brought into this more forlly". A direction, NOT a ruling. The three
 hypotheses of statements 1 to 3 are the shapes of sentences on file: the basement block's last sentence
 (ruled 28 November: a mark with no record is crossed by its re-entry, which keeps no record of what is
 recorded) and record 104 (ruled 3 December: brought back by carrying on, the same with a sign turned). They
 are carried here as hypotheses on any states, records and step. This seat's files of 3 December on call 3
 and on the square of a number, and of 4 December on tied walks, are not imported; nothing here needs them.
status: PROVED, of any states with the three hypotheses (statements 1 to 4), and of pairs of whole numbers
 (statements 5 to 7). NOT shown and not claimed: that any context of the six inputs has such a step; that the
 step from a walk to its mirror keeps no record; anything finer than four states; that two tied walks held
 together are held as a sum. No form of an input is typed or proposed.
statement: in words.
 1. (where_a_step_keeps_every_record_and_crosses_a_side_the_records_do_not_fix_the_state) Where a step keeps
    every record and crosses a side, the state one step on is another state with the same records, and no
    rule that reads only the records gives back both.
 2. (where_the_step_done_twice_also_turns_a_sign_the_records_allow_four_different_states) Where the step done
    twice also turns a sign, a state and the three states one, two and three steps on are four different
    states with the same records.
 3. (the_side_is_back_after_two_steps_the_sign_only_after_four_and_no_reading_the_step_keeps_tells_a_state_from_itself_two_steps_on)
    The side is back after two steps. The sign is turned after two and back after four. And no reading that
    the step keeps tells a state from the state two steps on: the same side with the sign turned.
 4. (where_a_step_leaves_a_side_as_it_is_no_number_of_steps_carries_a_state_to_the_other_side) The control.
    Where a step leaves a side as it is, no number of steps carries a state to a state on the other side.
 5. (a_walk_its_two_mirrors_and_its_reverse_are_four_different_numbers_the_mirrors_on_the_other_side_and_the_reverse_on_the_same_side_with_the_sign_turned)
    For two whole differences, neither nought: the walk, its mirror, its reverse and its mirror in the other
    axis are four different numbers. Read the side as whether the two differences have one sign, and the sign
    as whether the first is above nought. The two mirrors are on the other side. The reverse is on the same
    side with the sign turned.
 6. (the_step_to_the_next_mirror_and_the_knock_both_go_by_the_modulators_law_on_the_two_signs_and_the_knock_alone_exchanges_the_sizes)
    The step to the next mirror (turn over the second difference where the two have one sign, the first where
    they have not) takes the signs of the two differences by the modulator's law: the second's new sign is the
    reverse of the first's old one, and the first's new sign is the second's old one. It leaves the two sizes
    in place. The knock takes the signs by the same law and exchanges the sizes.
 7. (what_a_walk_shares_with_its_mirror_is_the_reverse_of_what_it_shares_with_its_other_mirror_and_held_with_them_it_holds_twice_one_difference)
    What a walk shares with its mirror, part by part, is the reverse of what it shares with its mirror in the
    other axis. Summed with the one it is twice the first difference on the first axis; with the other, twice
    the second on the second.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.TheStrip

/-- Statement 1. -/
theorem where_a_step_keeps_every_record_and_crosses_a_side_the_records_do_not_fix_the_state
    {S R : Type} (kept : S → R) (side : S → Bool) (re : S → S)
    (hkept : ∀ s, kept (re s) = kept s) (hcross : ∀ s, side (re s) = !side s) :
    (∀ s, re s ≠ s ∧ kept (re s) = kept s) ∧
      ∀ f : R → S, ∀ s, f (kept s) = s → f (kept (re s)) ≠ re s := by
  have hne : ∀ s, re s ≠ s := by
    intro s h
    have h1 := hcross s
    rw [h] at h1
    cases hs : side s <;> rw [hs] at h1 <;> exact absurd h1 (by decide)
  refine ⟨fun s => ⟨hne s, hkept s⟩, ?_⟩
  intro f s hf h2
  rw [hkept s, hf] at h2
  exact hne s h2.symm

/-- Statement 2. -/
theorem where_the_step_done_twice_also_turns_a_sign_the_records_allow_four_different_states
    {S R : Type} (kept : S → R) (side sign : S → Bool) (re : S → S)
    (hkept : ∀ s, kept (re s) = kept s) (hcross : ∀ s, side (re s) = !side s)
    (hsign : ∀ s, sign (re (re s)) = !sign s) (s : S) :
    (kept (re s) = kept s ∧ kept (re (re s)) = kept s ∧ kept (re (re (re s))) = kept s) ∧
      (s ≠ re s ∧ s ≠ re (re s) ∧ s ≠ re (re (re s)) ∧
        re s ≠ re (re s) ∧ re s ≠ re (re (re s)) ∧ re (re s) ≠ re (re (re s))) := by
  have bne : ∀ b : Bool, b ≠ !b := by intro b; cases b <;> decide
  have side1 : ∀ t, t ≠ re t := by
    intro t h
    have h1 := hcross t
    rw [← h] at h1
    exact bne _ h1
  have sign2 : ∀ t, t ≠ re (re t) := by
    intro t h
    have h1 := hsign t
    rw [← h] at h1
    exact bne _ h1
  have side3 : ∀ t, t ≠ re (re (re t)) := by
    intro t h
    have h1 : side (re (re (re t))) = !side t := by
      rw [hcross, hcross, hcross]; cases side t <;> rfl
    rw [← h] at h1
    exact bne _ h1
  refine ⟨⟨hkept s, ?_, ?_⟩, side1 s, sign2 s, side3 s, side1 (re s), sign2 (re s), side1 (re (re s))⟩
  · rw [hkept, hkept]
  · rw [hkept, hkept, hkept]

/-- Statement 3. -/
theorem the_side_is_back_after_two_steps_the_sign_only_after_four_and_no_reading_the_step_keeps_tells_a_state_from_itself_two_steps_on
    {S A : Type} (side sign : S → Bool) (re : S → S)
    (hcross : ∀ s, side (re s) = !side s) (hsign : ∀ s, sign (re (re s)) = !sign s) (s : S) :
    side (re (re s)) = side s ∧ sign (re (re s)) ≠ sign s ∧
      sign (re (re (re (re s)))) = sign s ∧
      ∀ r : S → A, (∀ t, r (re t) = r t) → r (re (re s)) = r s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcross, hcross]; cases side s <;> rfl
  · rw [hsign]; cases sign s <;> decide
  · rw [hsign, hsign]; cases sign s <;> rfl
  · intro r hr
    rw [hr, hr]

/-- Statement 4. The control. -/
theorem where_a_step_leaves_a_side_as_it_is_no_number_of_steps_carries_a_state_to_the_other_side
    {S : Type} (side : S → Bool) (re : S → S) (hstay : ∀ s, side (re s) = side s)
    (s t : S) (hst : side s ≠ side t) (n : ℕ) : Nat.iterate re n s ≠ t := by
  have key : ∀ (k : ℕ) (x : S), side (Nat.iterate re k x) = side x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ j ih =>
      intro x
      show side (Nat.iterate re j (re x)) = side x
      rw [ih (re x), hstay x]
  intro h
  apply hst
  rw [← h, key n s]

/-- Statement 5. -/
theorem a_walk_its_two_mirrors_and_its_reverse_are_four_different_numbers_the_mirrors_on_the_other_side_and_the_reverse_on_the_same_side_with_the_sign_turned
    (u v : ℤ) (hu : u ≠ 0) (hv : v ≠ 0) :
    (((u, v) : ℤ × ℤ) ≠ (u, -v) ∧ ((u, v) : ℤ × ℤ) ≠ (-u, -v) ∧ ((u, v) : ℤ × ℤ) ≠ (-u, v) ∧
        ((u, -v) : ℤ × ℤ) ≠ (-u, -v) ∧ ((u, -v) : ℤ × ℤ) ≠ (-u, v) ∧ ((-u, -v) : ℤ × ℤ) ≠ (-u, v)) ∧
      (decide (0 < u * (-v)) = !decide (0 < u * v) ∧ decide (0 < (-u) * v) = !decide (0 < u * v)) ∧
      (decide (0 < (-u) * (-v)) = decide (0 < u * v) ∧ decide (0 < -u) = !decide (0 < u)) := by
  have huv : u * v ≠ 0 := mul_ne_zero hu hv
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h; have := congrArg Prod.snd h; simp at this; omega
  · intro h; have := congrArg Prod.fst h; simp at this; omega
  · intro h; have := congrArg Prod.fst h; simp at this; omega
  · intro h; have := congrArg Prod.fst h; simp at this; omega
  · intro h; have := congrArg Prod.fst h; simp at this; omega
  · intro h; have := congrArg Prod.snd h; simp at this; omega
  · have e : u * (-v) = -(u * v) := by ring
    rw [e]
    by_cases hp : 0 < u * v
    · rw [decide_eq_true hp, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false hp, decide_eq_true (by omega)]; rfl
  · have e : (-u) * v = -(u * v) := by ring
    rw [e]
    by_cases hp : 0 < u * v
    · rw [decide_eq_true hp, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false hp, decide_eq_true (by omega)]; rfl
  · have e : (-u) * (-v) = u * v := by ring
    rw [e]
  · by_cases hp : 0 < u
    · rw [decide_eq_true hp, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false hp, decide_eq_true (by omega)]; rfl

/-- Statement 6. -/
theorem the_step_to_the_next_mirror_and_the_knock_both_go_by_the_modulators_law_on_the_two_signs_and_the_knock_alone_exchanges_the_sizes
    (u v : ℤ) (hu : u ≠ 0) (hv : v ≠ 0) :
    (decide (0 < (if 0 < u * v then ((u, -v) : ℤ × ℤ) else (-u, v)).2) = !decide (0 < u) ∧
        decide (0 < (if 0 < u * v then ((u, -v) : ℤ × ℤ) else (-u, v)).1) = decide (0 < v) ∧
        (if 0 < u * v then ((u, -v) : ℤ × ℤ) else (-u, v)).1.natAbs = u.natAbs ∧
        (if 0 < u * v then ((u, -v) : ℤ × ℤ) else (-u, v)).2.natAbs = v.natAbs) ∧
      (decide (0 < ((v, -u) : ℤ × ℤ).2) = !decide (0 < u) ∧
        decide (0 < ((v, -u) : ℤ × ℤ).1) = decide (0 < v) ∧
        ((v, -u) : ℤ × ℤ).1.natAbs = v.natAbs ∧ ((v, -u) : ℤ × ℤ).2.natAbs = u.natAbs) := by
  have flip : decide (0 < -u) = !decide (0 < u) := by
    by_cases hp : 0 < u
    · rw [decide_eq_true hp, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false hp, decide_eq_true (by omega)]; rfl
  refine ⟨?_, ⟨flip, rfl, rfl, by simp⟩⟩
  by_cases h : 0 < u * v
  · rw [if_pos h]
    have hsame : (0 < u ∧ 0 < v) ∨ (u < 0 ∧ v < 0) := pos_and_pos_or_neg_and_neg_of_mul_pos h
    refine ⟨?_, ?_, rfl, by simp⟩
    · show decide (0 < -v) = !decide (0 < u)
      rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have a1 : ¬ (0 < -v) := by omega
        rw [decide_eq_true h1, decide_eq_false a1]; rfl
      · have a1 : 0 < -v := by omega
        have a2 : ¬ (0 < u) := by omega
        rw [decide_eq_true a1, decide_eq_false a2]; rfl
    · show decide (0 < u) = decide (0 < v)
      rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [decide_eq_true h1, decide_eq_true h2]
      · have a1 : ¬ (0 < u) := by omega
        have a2 : ¬ (0 < v) := by omega
        rw [decide_eq_false a1, decide_eq_false a2]
  · rw [if_neg h]
    have huv : u * v ≠ 0 := mul_ne_zero hu hv
    have hneg : u * v < 0 := by omega
    have hdiff : (0 < u ∧ v < 0) ∨ (u < 0 ∧ 0 < v) := by
      rcases lt_trichotomy u 0 with h1 | h1 | h1
      · right
        refine ⟨h1, ?_⟩
        by_contra hc
        have hv' : v < 0 := by omega
        have : 0 < u * v := mul_pos_of_neg_of_neg h1 hv'
        omega
      · exact absurd h1 hu
      · left
        refine ⟨h1, ?_⟩
        by_contra hc
        have hv' : 0 < v := by omega
        have : 0 < u * v := mul_pos h1 hv'
        omega
    refine ⟨?_, ?_, by simp, rfl⟩
    · show decide (0 < v) = !decide (0 < u)
      rcases hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have a1 : ¬ (0 < v) := by omega
        rw [decide_eq_false a1, decide_eq_true h1]; rfl
      · have a1 : ¬ (0 < u) := by omega
        rw [decide_eq_true h2, decide_eq_false a1]; rfl
    · show decide (0 < -u) = decide (0 < v)
      rcases hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have a1 : ¬ (0 < -u) := by omega
        have a2 : ¬ (0 < v) := by omega
        rw [decide_eq_false a1, decide_eq_false a2]
      · have a1 : 0 < -u := by omega
        rw [decide_eq_true a1, decide_eq_true h2]

/-- Statement 7. -/
theorem what_a_walk_shares_with_its_mirror_is_the_reverse_of_what_it_shares_with_its_other_mirror_and_held_with_them_it_holds_twice_one_difference
    (u v : ℤ) :
    u * u + v * (-v) = -(u * (-u) + v * v) ∧
      ((u, v) : ℤ × ℤ) + (u, -v) = (2 * u, 0) ∧ ((u, v) : ℤ × ℤ) + (-u, v) = (0, 2 * v) := by
  refine ⟨by ring, ?_, ?_⟩
  · show ((u + u, v + -v) : ℤ × ℤ) = (2 * u, 0)
    rw [Prod.mk.injEq]
    constructor <;> ring
  · show ((u + -u, v + v) : ℤ × ℤ) = (0, 2 * v)
    rw [Prod.mk.injEq]
    constructor <;> ring

end APFSib.TheStrip
