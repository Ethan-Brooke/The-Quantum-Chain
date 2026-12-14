/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; not gated, not reviewed, not proposed for landing)
name: APFSib_the_calculus_does_not_give_the_twins_a_seven_mark_network_of_crosses_over_two_things_meets_A_B_Q_C_and_has_no_twins_no_half_turn_no_counts
title: The calculus does not give the twins: a seven-mark network of crosses over two things meets A, B, Q and C,
 and has no twins, no half turn and no counts
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences are read from FOUNDATION_INPUTS 2026-12-13.1; none is used here.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 17:17 Pacific, "add to lean...derive the twins from the calculus..." (a
 direction; not a ruling). Used: this packet's definitions and its third theorem file.
status: PROVED (standard axioms or fewer). No definitions.
statement: in words.
 1. sevenNet_crosses_over_two_different_things: every mark of sevenNet is a cross over two different things.
 2. seven_meets_A_B_Q_C: sevenNet halves, is read by marks 4 and 6 in quarter turns, and turns one mark at a time
    (its knocks take 4, 4, 3 and 3 steps).
 3. seven_has_no_twins: at sevenHeld, mark 1 (the way 2, marked only at the second held state) has no twin: no mark
    is marked only at the fourth.
 4. sevenNet_has_no_twins_at_any_held_states: and no choice of held states, reading marks and knocks meeting A, B, Q
    and C on sevenNet has the twins; so none has the half turn or the counts.
 5. the_twins_do_not_follow_from_A_B_Q_C: some network of crosses over two things meets A, B, Q and C and lacks
    the twins.
note: What it shows. The calculus, with what the chain reads of a ring (A, B, Q, C), does not give the twins, nor S,
 nor eight: sevenNet is drawn wholly in the calculus's own crosses, and E4's design is one more mark. So the twins
 are a further sentence, whatever its source. No lane. No claim that the transfer is forced, that the carrier gap
 is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_every_mark_having_its_twin_two_knocks_on_is_enough_no_network_of_seven_marks_or_fewer_meets_A_B_Q_C_and_the_twins_weaker_than_the_half_turn
import Definitions.Def_APFSib_ASevenMarkNetworkOfCrossesOverTwoThingsThatHalvesWithoutTwins

set_option autoImplicit false

namespace APFSib.EightMarks

/-- 1. Every mark of sevenNet is a cross over two different things. -/
theorem sevenNet_crosses_over_two_different_things : ∀ i : Fin 7, (sevenNet i).card = 2 := by
  decide

/-- 2. sevenNet meets A, B, Q and C. -/
theorem seven_meets_A_B_Q_C :
    Halves sevenNet sevenHeld ∧ ReadByTwo sevenHeld 4 6 ∧ QuarterTurns sevenHeld 4 6 ∧
      OneAtATime sevenNet sevenHeld := by
  have held : ∀ c : Fin 4, step sevenNet (inputAt c) (sevenHeld c) = sevenHeld c := by
    intro c
    fin_cases c <;> decide +kernel
  have four : ∀ c : Fin 4, run sevenNet (inputAt (c + 1)) (sevenHeld c) 4 = sevenHeld (c + 1) := by
    intro c
    fin_cases c <;> decide +kernel
  refine ⟨⟨held, fun c => ⟨4, four c⟩, 4, by decide, by decide⟩, ⟨by decide, by decide⟩, ?_, ?_⟩
  · unfold QuarterTurns
    decide
  · intro c t
    rcases Nat.lt_or_ge t 4 with ht | ht
    · interval_cases t <;> fin_cases c <;> decide +kernel
    · have hfix : ∀ s, 4 ≤ s → run sevenNet (inputAt (c + 1)) (sevenHeld c) s = sevenHeld (c + 1) := by
        intro s hs
        obtain ⟨k, rfl⟩ : ∃ k, s = 4 + k := ⟨s - 4, by omega⟩
        rw [← run_add, four c, run_fixed _ _ _ (held (c + 1))]
      rw [hfix (t + 1) (by omega), hfix t ht]
      simp

/-- 3. At sevenHeld, mark 1 has no twin. -/
theorem seven_has_no_twins : ¬ EveryMarkHasItsTwinTwoKnocksOn sevenHeld := by
  intro hT
  obtain ⟨j, hj⟩ := hT 1
  revert hj
  revert j
  decide

/-- 4. No held states, reading marks and knocks that meet A, B, Q and C on sevenNet have the twins; so none has
the half turn or the counts. -/
theorem sevenNet_has_no_twins_at_any_held_states (h : Fin 4 → Fin 7 → Bool) (p q : Fin 7)
    (hA : Halves sevenNet h) (hB : ReadByTwo h p q) (hQ : QuarterTurns h p q)
    (hC : OneAtATime sevenNet h) :
    ¬ EveryMarkHasItsTwinTwoKnocksOn h ∧ ¬ HalfTurn sevenNet h ∧ ¬ SameCountsTwoKnocksOn h := by
  refine ⟨fun hT => no_network_of_seven_marks_or_fewer_with_twins le_rfl sevenNet h p q hA hB hQ hC hT,
    fun hS => no_network_of_seven_marks_or_fewer_with_twins le_rfl sevenNet h p q hA hB hQ hC
      (the_half_turn_gives_twins sevenNet h hS),
    fun hS => no_network_of_seven_marks_or_fewer_with_twins le_rfl sevenNet h p q hA hB hQ hC
      (the_counts_give_twins h hS)⟩

/-- 5. The twins do not follow from A, B, Q and C, for networks of crosses over two things. -/
theorem the_twins_do_not_follow_from_A_B_Q_C :
    ∃ (w : Net 7) (h : Fin 4 → Fin 7 → Bool) (p q : Fin 7), (∀ i, (w i).card = 2) ∧ Halves w h ∧
      ReadByTwo h p q ∧ QuarterTurns h p q ∧ OneAtATime w h ∧ ¬ EveryMarkHasItsTwinTwoKnocksOn h :=
  ⟨sevenNet, sevenHeld, 4, 6, sevenNet_crosses_over_two_different_things, seven_meets_A_B_Q_C.1,
    seven_meets_A_B_Q_C.2.1, seven_meets_A_B_Q_C.2.2.1, seven_meets_A_B_Q_C.2.2.2, seven_has_no_twins⟩

end APFSib.EightMarks
