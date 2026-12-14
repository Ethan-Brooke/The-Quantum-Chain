/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; not gated, not reviewed, not proposed for landing)
name: APFSib_no_network_of_seven_marks_or_fewer_halves_is_read_by_two_in_quarter_turns_turns_one_mark_at_a_time_and_has_the_half_turn_so_E4s_eight_are_the_least
title: No network of seven marks or fewer halves, is read by two marks in quarter turns, turns one mark at a time
 and has the half turn as a renaming; E4 does, with eight; so eight is the least
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences are read from FOUNDATION_INPUTS 2026-12-13.1; none is used here.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 16:20 Pacific, "need to finish this - lets proceed" (a direction; not a
 ruling), on Sib 424's finding by SAT that A, B, Q, C and S force eight marks. Used: this packet's definitions and
 its sibling theorem file; the archive's eightStep (Def_LawsOfForm_Modulator).
status: PROVED (standard axioms or fewer; the search is run by the kernel, decide +kernel, not native code).
 No definitions.
statement: in words.
 1. search_eq_false_of_le_seven: for n at most 7 the search finds nothing.
 2. the_half_turn_gives_the_counts: S gives the counts two knocks on.
 3. no_network_of_seven_marks_or_fewer_with_the_counts: no network of at most seven marks, crosses over any
    sets, meets A, B, Q, C and the counts. So the counts, and not all of S, are what eight needs.
 4. no_network_of_seven_marks_or_fewer_meets_all: none meets A, B, Q, C and S.
 5. e4Net_step_is_eightStep: the network e4Net steps as the archive's eightStep.
 6. e4_meets_all: E4 meets A, B, Q, C and S, read by marks 3 and 7, with the renaming 0 and 4, 1 and 5, 2 and 3,
    6 and 7.
 7. eight_is_the_least: some network of eight marks meets all five; none of fewer does.
note: What is not shown here: that E4 is the only network of eight with crosses over two things (Sib 424, by SAT;
 not typed); anything for steps taken other than all at once, beyond C itself (C makes every order the step's own
 run); that S is on file. S is a reading, not an input or a ruling. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_search_finds_every_network_of_marks_that_halves_is_read_by_two_in_quarter_turns_turns_one_mark_at_a_time_and_has_the_counts_two_knocks_on
import Definitions.Def_LawsOfForm_Modulator
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace APFSib.EightMarks

/-- 1. For seven marks or fewer the search finds nothing (run by the kernel). -/
theorem search_eq_false_of_le_seven : ∀ n, n ≤ 7 → search n = false := by
  intro n hn
  interval_cases n
  all_goals decide +kernel

/-- 2. The half turn as a renaming gives the counts two knocks on. -/
theorem the_half_turn_gives_the_counts {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool)
    (hS : HalfTurn w h) : SameCountsTwoKnocksOn h := by
  obtain ⟨σ, _, hσ⟩ := hS
  have key : ∀ i, (fun c => h c (σ i)) = fun c => h (c + 2) i := by
    intro i
    funext c
    have h1 := hσ (c + 2) i
    have e : c + 2 + 2 = c := by fin_cases c <;> rfl
    rw [e] at h1
    exact h1
  intro P
  apply Finset.card_equiv σ.symm
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have k := key (σ.symm i)
  simp only [Equiv.apply_symm_apply] at k
  rw [k]

/-- 3. No network of seven marks or fewer meets A, B, Q, C and the counts two knocks on. -/
theorem no_network_of_seven_marks_or_fewer_with_the_counts {n : ℕ} (hn : n ≤ 7) (w : Net n)
    (h : Fin 4 → Fin n → Bool) (p q : Fin n) (hA : Halves w h) (hB : ReadByTwo h p q)
    (hQ : QuarterTurns h p q) (hC : OneAtATime w h) (hS : SameCountsTwoKnocksOn h) : False := by
  have h1 := search_finds w h p q hA hB hQ hC hS
  rw [search_eq_false_of_le_seven n hn] at h1
  exact Bool.false_ne_true h1

/-- 4. No network of seven marks or fewer meets A, B, Q, C and S. -/
theorem no_network_of_seven_marks_or_fewer_meets_all {n : ℕ} (hn : n ≤ 7) (w : Net n) :
    ¬ MeetsAll w := by
  rintro ⟨h, p, q, hA, hB, hQ, hC, hS⟩
  exact no_network_of_seven_marks_or_fewer_with_the_counts hn w h p q hA hB hQ hC
    (the_half_turn_gives_the_counts w h hS)

/-- 5. e4Net steps as the archive's eightStep. -/
theorem e4Net_step_is_eightStep (a : Bool) (z : Fin 8 → Bool) :
    step e4Net a z = LawsOfForm.eightStep a z := by
  funext i
  fin_cases i <;>
  · simp only [step, cross, e4Net, LawsOfForm.eightStep, LawsOfForm.nor2]
    simp [valueOf]

/-- 6. E4 meets A, B, Q, C and S. -/
theorem e4_meets_all : MeetsAll e4Net := by
  refine ⟨![![false, false, true, false, true, false, false, true],
      ![false, false, true, false, false, true, true, false],
      ![true, false, false, true, false, false, true, false],
      ![false, true, false, true, false, false, false, true]], 3, 7, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, 3, by decide, by decide⟩
    · intro c
      fin_cases c <;> decide +kernel
    · intro c
      exact ⟨4, by fin_cases c <;> decide +kernel⟩
  · exact ⟨by decide, by decide⟩
  · unfold QuarterTurns
    decide
  · intro c t
    rcases Nat.lt_or_ge t 4 with ht | ht
    · interval_cases t <;> fin_cases c <;> decide +kernel
    · have held : ∀ c : Fin 4, step e4Net (inputAt c)
          (![![false, false, true, false, true, false, false, true],
            ![false, false, true, false, false, true, true, false],
            ![true, false, false, true, false, false, true, false],
            ![false, true, false, true, false, false, false, true]] c) =
          ![![false, false, true, false, true, false, false, true],
            ![false, false, true, false, false, true, true, false],
            ![true, false, false, true, false, false, true, false],
            ![false, true, false, true, false, false, false, true]] c := by
        intro c
        fin_cases c <;> decide +kernel
      have four : ∀ c : Fin 4, run e4Net (inputAt (c + 1))
          (![![false, false, true, false, true, false, false, true],
            ![false, false, true, false, false, true, true, false],
            ![true, false, false, true, false, false, true, false],
            ![false, true, false, true, false, false, false, true]] c) 4 =
          ![![false, false, true, false, true, false, false, true],
            ![false, false, true, false, false, true, true, false],
            ![true, false, false, true, false, false, true, false],
            ![false, true, false, true, false, false, false, true]] (c + 1) := by
        intro c
        fin_cases c <;> decide +kernel
      have hfix : ∀ s, 4 ≤ s → run e4Net (inputAt (c + 1))
          (![![false, false, true, false, true, false, false, true],
            ![false, false, true, false, false, true, true, false],
            ![true, false, false, true, false, false, true, false],
            ![false, true, false, true, false, false, false, true]] c) s =
          ![![false, false, true, false, true, false, false, true],
            ![false, false, true, false, false, true, true, false],
            ![true, false, false, true, false, false, true, false],
            ![false, true, false, true, false, false, false, true]] (c + 1) := by
        intro s hs
        obtain ⟨k, rfl⟩ : ∃ k, s = 4 + k := ⟨s - 4, by omega⟩
        rw [← run_add, four c, run_fixed _ _ _ (held (c + 1))]
      rw [hfix (t + 1) (by omega), hfix t ht]
      simp
  · refine ⟨⟨![4, 5, 3, 2, 0, 1, 7, 6], ![4, 5, 3, 2, 0, 1, 7, 6], by decide, by decide⟩, ?_, ?_⟩
    · intro i
      fin_cases i <;> decide +kernel
    · intro c i
      fin_cases c <;> fin_cases i <;> rfl

/-- 7. Eight is the least: a network of eight marks meets A, B, Q, C and S, and none of fewer does. -/
theorem eight_is_the_least :
    (∃ w : Net 8, MeetsAll w) ∧ ∀ n, n < 8 → ∀ w : Net n, ¬ MeetsAll w :=
  ⟨⟨e4Net, e4_meets_all⟩, fun n hn w => no_network_of_seven_marks_or_fewer_meets_all (by omega) w⟩

end APFSib.EightMarks
