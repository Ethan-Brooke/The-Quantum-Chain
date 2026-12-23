/-
name: APFSib_cells_that_each_read_only_themselves_and_one_other_can_be_drawn_as_marks_with_a_fixed_number_of_marks_for_each_cell
title: Cells that each read only themselves and one other can be drawn as marks, with a fixed number of marks for each cell
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, members in gear, Closet 88314f727, 22 December 2026, on the author's words to him of 18:43 on the rate of growth, "Think how many qbits there are"; research, carried under
 record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. cellMarks_drawn, cellMarks_comes: such cells can be drawn as marks, each drawn exactly when nothing it reads is drawn, three steps for one step of the cells.
 2. kinds, cellMarks_card: with a states for a cell, it takes 2 a + a^2 marks for each cell, however many cells there are.
 3. cellMarks_howOften: if the cells come round, an answer read off them comes as often as in one round.
note: Of cells and marks alone. Nothing is said here of a trial or of a chance. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_CellsThatReadThemselvesAndOneOtherDrawnAsMarksOfThreeKinds
import Theorems.Thm_APFSib_with_every_record_kept_trials_in_a_row_are_one_trial_by_whose_account_the_strings_come_as_products_and_the_count_scatters_as_in_independent_trials
import Theorems.Thm_APFSib_two_members_asked_side_by_side_answer_in_the_one_share_times_the_other_and_marks_that_go_through_a_trials_own_account_give_each_answer_its_share
import Definitions.Def_APFSib_MembersAskedSideBySideTheSecondAskedAfterTheFirstAndManyAskedAtOnceOrInARow
import Definitions.Def_APFSib_MarksThatGoThroughATrialsAccountManyMembersPreparedAlikeAndTheStringThatAnAnswerSays

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open scoped Topology

variable {k : ℕ}

section cells

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] (p : I → I) (φ : I → A → A → A) (s₀ : I → A) (r : (I → A) → Fin k)

omit [DecidableEq A] in
theorem kinds : Fintype.card (Kind A) = 2 * Fintype.card A + Fintype.card A ^ 2 := by
  have e : Kind A ≃ A ⊕ (A × A) ⊕ A :=
    { toFun := fun | .at_ a => .inl a | .reads a a' => .inr (.inl (a, a')) | .not_ a => .inr (.inr a)
      invFun := fun | .inl a => .at_ a | .inr (.inl x) => .reads x.1 x.2 | .inr (.inr a) => .not_ a
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with a | ⟨a, a'⟩ | a <;> rfl }
  rw [Fintype.card_congr e]; simp only [Fintype.card_sum, Fintype.card_prod]; ring

theorem cellMarks_drawn (t : ℕ) : (cellMarks p φ s₀ r).drawnAt t = standsAt p φ s₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      show (cellMarks p φ s₀ r).next^[t + 1] _ = _
      rw [Function.iterate_succ_apply']
      show (cellMarks p φ s₀ r).next ((cellMarks p φ s₀ r).drawnAt t) = _
      rw [ih]
      funext ⟨i, m⟩
      show (!(cellReads p φ (i, m)).any (standsAt p φ s₀ t)) = _
      cases m with
      | at_ a =>
          simp only [cellReads, List.any_cons, List.any_nil, Bool.or_false, standsAt, Bool.not_not]
      | reads a a' =>
          rw [show standsAt p φ s₀ (t + 1) (i, .reads a a') = decide ((stepAll p φ)^[t / 3 + 1] s₀ i = a ∧ (stepAll p φ)^[t / 3 + 1] s₀ (p i) = a') by
            simp only [standsAt]; rw [show (t + 1 + 2) / 3 = t / 3 + 1 by omega]]
          rw [Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true, decide_eq_true_iff]
          constructor
          · intro h
            constructor
            · by_contra c
              exact h ⟨(i, .at_ ((stepAll p φ)^[t / 3 + 1] s₀ i)), List.mem_append_left _ (List.mem_map.2 ⟨_, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, c⟩), rfl⟩), by simp [standsAt]⟩
            · by_contra c
              exact h ⟨(p i, .at_ ((stepAll p φ)^[t / 3 + 1] s₀ (p i))), List.mem_append_right _ (List.mem_map.2 ⟨_, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, c⟩), rfl⟩), by simp [standsAt]⟩
          · rintro ⟨h, h'⟩ ⟨x, hx, dx⟩
            rcases List.mem_append.1 hx with hx | hx
            · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
              have ne := (Finset.mem_filter.1 (Finset.mem_toList.1 hy)).2
              simp only [standsAt, decide_eq_true_iff] at dx
              exact ne (dx.symm.trans h)
            · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
              have ne := (Finset.mem_filter.1 (Finset.mem_toList.1 hy)).2
              simp only [standsAt, decide_eq_true_iff] at dx
              exact ne (dx.symm.trans h')
      | not_ a =>
          simp only [standsAt]
          congr 1
          rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff, show (t + 1 + 1) / 3 + 1 = (t + 2) / 3 + 1 by omega, Function.iterate_succ_apply']
          constructor
          · rintro ⟨x, hx, dx⟩
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
            simp only [standsAt, decide_eq_true_iff] at dx
            show φ i _ _ = a
            rw [dx.1, dx.2]; exact (Finset.mem_filter.1 (Finset.mem_toList.1 hy)).2
          · intro h
            exact ⟨_, List.mem_map.2 ⟨((stepAll p φ)^[(t + 2) / 3] s₀ i, (stepAll p φ)^[(t + 2) / 3] s₀ (p i)), Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), rfl⟩,
              by simp [standsAt]⟩

/-- **65. Cells can be drawn, so many marks for each.** The marks say what the cells say, at three steps for one. -/
theorem cellMarks_comes (t : ℕ) : (cellMarks p φ s₀ r).comes t = r ((stepAll p φ)^[t / 3 + 1] s₀) := by
  show (cellMarks p φ s₀ r).answer ((cellMarks p φ s₀ r).drawnAt t) = _
  rw [cellMarks_drawn]
  show r _ = _
  congr 1; funext i
  have ex : ∃ a, standsAt p φ s₀ t (i, .at_ a) = true := ⟨(stepAll p φ)^[t / 3 + 1] s₀ i, by simp [standsAt]⟩
  rw [dif_pos ex]
  have h : (stepAll p φ)^[t / 3 + 1] s₀ i = ex.choose := of_decide_eq_true ex.choose_spec
  exact h.symm

theorem cellMarks_card : @Fintype.card (cellMarks p φ s₀ r).ι (cellMarks p φ s₀ r).fin = Fintype.card I * (2 * Fintype.card A + Fintype.card A ^ 2) := by
  show Fintype.card (I × Kind A) = _
  rw [Fintype.card_prod, kinds]

/-- If the cells come round in `b` steps, how often an answer comes is its count in one round. -/
theorem cellMarks_howOften (b : ℕ) (hb : 1 ≤ b) (round : ∀ q, (stepAll p φ)^[q + b] s₀ = (stepAll p φ)^[q] s₀) (o : Fin k) :
    (cellMarks p φ s₀ r).howOften o = (((Finset.range b).filter fun q => r ((stepAll p φ)^[q + 1] s₀) = o).card : ℝ) / b := by
  rw [(cellMarks p φ s₀ r).howOften_eq 0 (3 * b) (by omega) (fun t _ => by
    rw [cellMarks_comes, cellMarks_comes, show (t + 3 * b) / 3 + 1 = t / 3 + 1 + b by omega, round]) o]
  have three : ∀ N, comings (cellMarks p φ s₀ r).comes o (3 * N) = 3 * ((Finset.range N).filter fun q => r ((stepAll p φ)^[q + 1] s₀) = o).card := fun N => by
    induction N with
    | zero => rw [Finset.range_zero, Finset.filter_empty]; simp [comings]
    | succ N ih =>
        rw [show 3 * (N + 1) = 3 * N + 1 + 1 + 1 by ring, comings_succ, comings_succ, comings_succ, ih, cellMarks_comes, cellMarks_comes, cellMarks_comes,
          show 3 * N / 3 = N by omega, show (3 * N + 1) / 3 = N by omega, show (3 * N + 1 + 1) / 3 = N by omega, Finset.range_add_one, Finset.filter_insert]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem fun h => absurd (Finset.mem_range.1 (Finset.mem_filter.1 h).1) (lt_irrefl _)]; ring
        · ring
  rw [zero_add, three, show comings (cellMarks p φ s₀ r).comes o 0 = 0 by simp [comings], Nat.sub_zero]
  have b0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  push_cast; field_simp

end cells

end APFSib.ClosingOnTheOccupant
