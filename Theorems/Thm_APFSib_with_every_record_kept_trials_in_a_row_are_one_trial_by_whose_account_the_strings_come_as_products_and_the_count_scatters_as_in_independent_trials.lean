/-
name: APFSib_with_every_record_kept_trials_in_a_row_are_one_trial_by_whose_account_the_strings_come_as_products_and_the_count_scatters_as_in_independent_trials
title: With every record kept, trials in a row are one trial, by whose account the strings come as products and the count scatters as in independent trials
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the scatter: trials in a row, with every record kept, are one trial, Closet 5110ffd8e, 22 December 2026, on the author's word to him of 18:29, "Good proceed.";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. of_sideBySide, one_after_another: asked side by side, or the second after the first with its record kept, two answers have the one's share by the other's.
 2. what_has_come_tells_nothing: by the marks of the whole account, of the comings in which the first answer was o, the second is x as often as if nothing had come before.
 3. of_ofMany, of_inARow, spread: for N members, at once or one after another, a string's share is the product of its answers' own.
 4. the_scatter: by the marks of the whole account the strings come so; the count of an answer of share p lies about N p, with N p (1 - p) for its scatter squared; and all but
    p (1 - p) / (N d^2) of the comings, or fewer, have that answer to d of p.
note: It is said of all the comings of one account, that of the whole record. It is not said of any one coming: which strings the one kept record can be is left open, and by Auditor
 294's `accountStart` the first coming of an account can be an answer of share nought. That trials are run by such marks is a reading, and is not ruled. No probability rule is derived. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_MembersAskedSideBySideTheSecondAskedAfterTheFirstAndManyAskedAtOnceOrInARow
import Theorems.Thm_APFSib_two_members_asked_side_by_side_answer_in_the_one_share_times_the_other_and_marks_that_go_through_a_trials_own_account_give_each_answer_its_share
import Theorems.Thm_APFSib_finitely_many_marks_can_keep_a_trials_account_and_run_so_every_trial_meets_the_five_conditions_and_gives_each_answer_its_share
import Definitions.Def_APFSib_MarksThatGoThroughATrialsAccountManyMembersPreparedAlikeAndTheStringThatAnAnswerSays
import Definitions.Def_APFSib_ARuleOnFinitelyManyStatesDrawnAsMarksAndTheMarksOfAnAccount

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Topology

variable {k j n m : ℕ} (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

include heps hT in
theorem of_sideBySide (P : Prep n) (Q : Prep m) (M : Full eps (T n) k) (R : Full eps (T m) j) (o : Fin k) (x : Fin j) :
    (M.sideBySide eps heps T hT R).of eps (T (n * m)) (besideIt P Q) (finProdFinEquiv (o, x)) = M.of eps (T n) P o * R.of eps (T m) Q x := by
  have h := shares_beside eps heps T hT P Q M R (M.sideBySide eps heps T hT R) (finProdFinEquiv (o, x)) (by
    show does (M.L * R.L) (branchOfBoth (M.S _) (R.S _)) = _; exact does_both _ _ _ _)
  rwa [Equiv.symm_apply_apply] at h

include heps hT in
/-- **62. One after another is the same.** Ask the first member and keep its record. Then ask the second. The two answers together have
the share that they have when the two are asked side by side: the one's share by the other's. -/
theorem one_after_another (P : Prep n) (Q : Prep m) (M : Full eps (T n) k) (R : Full eps (T m) j) (o : Fin k) (x : Fin j) :
    ((M.alongside eps heps T hT m).andThen eps heps (T (n * m)) (hT _) (R.onTheSecond eps heps T hT n k)).of eps (T (n * m)) (besideIt P Q) (finProdFinEquiv (o, x)) =
      M.of eps (T n) P o * R.of eps (T m) Q x := by
  have e : ∀ g : ℕ, does 1 ([[]] : Branch g) = 1 := fun g => by simp [does, runNum, ract]
  have h := shares_beside eps heps T hT P Q M R (z := finProdFinEquiv (o, x)) (W := (M.alongside eps heps T hT m).andThen eps heps (T (n * m)) (hT _) (R.onTheSecond eps heps T hT n k)) (by
    show does ((1 * R.L) * (M.L * 1)) (through (branchOfBoth [[]] (R.S _)) (branchOfBoth (M.S _) [[]]) [[]]) = _
    rw [does_through, does_both, does_both, both_mul, e, e, one_mul, mul_one])
  rwa [Equiv.symm_apply_apply] at h

include heps hT in
/-- **63. What has come tells nothing of what comes next.** Let one trial be made and its record kept, and then another on a fresh member.
The two are one trial. By the marks of its account, both answers come as often as the one times the other. So of the comings in which the first
answer was `o`, the second is `x` as often as if nothing had come before. -/
theorem what_has_come_tells_nothing (P : Prep n) (Q : Prep m) (M : Full eps (T n) k) (R : Full eps (T m) j) (μ : Marks k) (ν : Marks j) (κ : Marks (k * j))
    (hμ : ByItsAccount eps T P M μ) (hν : ByItsAccount eps T Q R ν)
    (hκ : ByItsAccount eps T (besideIt P Q) ((M.alongside eps heps T hT m).andThen eps heps (T (n * m)) (hT _) (R.onTheSecond eps heps T hT n k)) κ) (o : Fin k) (x : Fin j) :
    κ.howOften (finProdFinEquiv (o, x)) = μ.howOften o * ν.howOften x ∧
      (μ.howOften o ≠ 0 → κ.howOften (finProdFinEquiv (o, x)) / ∑ y, κ.howOften (finProdFinEquiv (o, y)) = ν.howOften x) := by
  have e : ∀ y, κ.howOften (finProdFinEquiv (o, y)) = μ.howOften o * ν.howOften y := fun y => by
    rw [(by_its_account eps heps T hT _ _).2 κ hκ, (by_its_account eps heps T hT _ _).2 μ hμ, (by_its_account eps heps T hT _ _).2 ν hν]
    exact one_after_another eps heps T hT P Q M R o y
  refine ⟨e x, fun h => ?_⟩
  simp only [e]
  rw [← Finset.mul_sum, ν.every_answer_has_a_how_often.2.2.1, mul_one, mul_div_cancel_left₀ _ h]

include heps hT in
/-- The share of a string is the product of its answers' own. -/
theorem of_ofMany (P : Prep n) (M : Full eps (T n) k) (N : ℕ) (z : Fin (rings k N)) :
    (M.ofMany eps heps T hT N).of eps (T (rings n N)) (many P N) z = ((said N z).map (M.of eps (T n) P)).prod := by
  induction N with
  | zero =>
      have h : ∑ z : Fin 1, (askNothing eps heps T hT).of eps (T 1) (ones 1 le_rfl) z = 1 := (askNothing eps heps T hT).all (alone (ones 1 le_rfl))
      rw [Fin.sum_univ_one] at h
      have e : ∀ z : Fin 1, (askNothing eps heps T hT).of eps (T 1) (ones 1 le_rfl) z = 1 := fun z => by rw [Subsingleton.elim z 0]; exact h
      exact e z
  | succ N ih =>
      obtain ⟨⟨x, y⟩, rfl⟩ := (finProdFinEquiv (m := k) (n := rings k N)).surjective z
      have h := of_sideBySide eps heps T hT P (many P N) M (M.ofMany eps heps T hT N) x y
      rw [ih] at h
      refine h.trans ?_
      rw [said_next, List.map_cons, List.prod_cons]

include heps hT in
/-- One after another or side by side, a string has the same share. -/
theorem of_inARow (P : Prep n) (M : Full eps (T n) k) (N : ℕ) (z : Fin (rings k N)) :
    (M.inARow eps heps T hT N).of eps (T (rings n N)) (many P N) z = (M.ofMany eps heps T hT N).of eps (T (rings n N)) (many P N) z := by
  induction N with
  | zero => rfl
  | succ N ih =>
      obtain ⟨⟨x, y⟩, rfl⟩ := (finProdFinEquiv (m := k) (n := rings k N)).surjective z
      refine (one_after_another eps heps T hT P (many P N) M (M.inARow eps heps T hT N) x y).trans ?_
      rw [ih]
      exact (of_sideBySide eps heps T hT P (many P N) M (M.ofMany eps heps T hT N) x y).symm

include heps hT in
theorem spread (P : Prep n) (M : Full eps (T n) k) (o : Fin k) (N : ℕ) (c : ℝ) :
    ∑ z, (M.ofMany eps heps T hT N).of eps (T (rings n N)) (many P N) z * (c - (said N z).count o) ^ 2 =
      N * M.of eps (T n) P o * (1 - M.of eps (T n) P o) + (c - N * M.of eps (T n) P o) ^ 2 := by
  have one : ∑ x, M.of eps (T n) P x = 1 := M.all (alone P)
  have all : ∀ N, ∑ z, (M.ofMany eps heps T hT N).of eps (T (rings n N)) (many P N) z = 1 := fun N => (M.ofMany eps heps T hT N).all (alone (many P N))
  simp only [of_ofMany] at all ⊢
  induction N generalizing c with
  | zero =>
      show ∑ z : Fin 1, _ = _
      rw [Fin.sum_univ_one]; simp [said]
  | succ N ih =>
      set p := M.of eps (T n) P o
      have inner : ∀ x, ∑ y, ((said (N + 1) (finProdFinEquiv (x, y))).map (M.of eps (T n) P)).prod * (c - (said (N + 1) (finProdFinEquiv (x, y))).count o) ^ 2 =
          M.of eps (T n) P x * (N * p * (1 - p) + (c - N * p) ^ 2) + (if x = o then M.of eps (T n) P x else 0) * (1 - 2 * (c - N * p)) := fun x => by
        simp only [said_next, List.map_cons, List.prod_cons, List.count_cons, mul_assoc]
        rw [← Finset.mul_sum]
        by_cases a : x = o
        · subst a
          have := ih (c - 1)
          simp only [beq_self_eq_true, if_true, Nat.cast_add, Nat.cast_one]
          rw [show ∑ y, ((said N y).map (M.of eps (T n) P)).prod * (c - (((said N y).count x : ℝ) + 1)) ^ 2 = _ from
            (Finset.sum_congr rfl fun y _ => by ring).trans this]
          simp only [p]; ring
        · simp only [beq_iff_eq, if_neg a, add_zero, ih c]; ring
      have go := Equiv.sum_comp (finProdFinEquiv (m := k) (n := rings k N))
        fun z => ((said (N + 1) z).map (M.of eps (T n) P)).prod * (c - (said (N + 1) z).count o) ^ 2
      refine go.symm.trans ?_
      rw [Fintype.sum_prod_type]; simp only [inner]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, one, Finset.sum_ite_eq' Finset.univ o, if_pos (Finset.mem_univ _)]
      push_cast; ring

include heps hT in
/-- **64. Of any number.** Prepare `N` members alike, ask each the same, all at once or one after another, and keep every record. That is one
trial, and its answer is a string. By the marks of its account:
a string comes as often as the product of its answers' own;
the count of any one answer in it lies about `N p`, and its scatter is `N p (1 - p)`, exactly as for independent trials;
and all but `p (1 - p) / (N δ²)` of the comings, or fewer, have that answer to `δ` of its own `p`. -/
theorem the_scatter (P : Prep n) (M : Full eps (T n) k) (μ : Marks k) (hμ : ByItsAccount eps T P M μ) (N : ℕ) (W : Full eps (T (rings n N)) (rings k N))
    (hW : W = M.ofMany eps heps T hT N ∨ W = M.inARow eps heps T hT N) (κ : Marks (rings k N)) (hκ : ByItsAccount eps T (many P N) W κ) (o : Fin k) :
    (∀ z, κ.howOften z = ((said N z).map μ.howOften).prod) ∧
      ∑ z, κ.howOften z * (((said N z).count o : ℝ) - N * μ.howOften o) ^ 2 = N * μ.howOften o * (1 - μ.howOften o) ∧
      ∀ δ : ℝ, 0 < δ → 1 ≤ N → (∑ z, if δ ≤ |((said N z).count o : ℝ) / N - μ.howOften o| then κ.howOften z else 0) ≤ μ.howOften o * (1 - μ.howOften o) / (N * δ ^ 2) := by
  have a : ∀ z, κ.howOften z = (M.ofMany eps heps T hT N).of eps (T (rings n N)) (many P N) z := fun z => by
    rw [(by_its_account eps heps T hT _ _).2 κ hκ]
    rcases hW with rfl | rfl
    · rfl
    · exact of_inARow eps heps T hT P M N z
  have b : μ.howOften = M.of eps (T n) P := funext ((by_its_account eps heps T hT _ _).2 μ hμ)
  have s := spread eps heps T hT P M o N (N * M.of eps (T n) P o)
  rw [sub_self, zero_pow two_ne_zero, add_zero] at s
  have s' : ∑ z, κ.howOften z * (((said N z).count o : ℝ) - N * μ.howOften o) ^ 2 = N * μ.howOften o * (1 - μ.howOften o) := by
    rw [b, ← s]; exact Finset.sum_congr rfl fun z _ => by rw [a]; ring
  refine ⟨fun z => by rw [a, b]; exact of_ofMany eps heps T hT P M N z, s', fun δ hδ hN => ?_⟩
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have pos := κ.every_answer_has_a_how_often.2.2.2
  rw [le_div_iff₀ (by positivity), Finset.sum_mul]
  have term : ∀ z, (if δ ≤ |((said N z).count o : ℝ) / N - μ.howOften o| then κ.howOften z else 0) * (N * δ ^ 2) ≤
      κ.howOften z * (((said N z).count o : ℝ) - N * μ.howOften o) ^ 2 / N := fun z => by
    split_ifs with h
    · have e : (((said N z).count o : ℝ) - N * μ.howOften o) ^ 2 = N ^ 2 * |((said N z).count o : ℝ) / N - μ.howOften o| ^ 2 := by rw [sq_abs]; field_simp
      have q : δ ^ 2 ≤ |((said N z).count o : ℝ) / N - μ.howOften o| ^ 2 := by gcongr
      rw [e, le_div_iff₀ N0]
      have := mul_le_mul_of_nonneg_left q (mul_nonneg (pos z) (sq_nonneg (N : ℝ)))
      nlinarith
    · rw [zero_mul]; exact div_nonneg (mul_nonneg (pos z) (sq_nonneg _)) N0.le
  refine (Finset.sum_le_sum fun z _ => term z).trans ?_
  rw [← Finset.sum_div, s']
  apply le_of_eq; field_simp

end APFSib.ClosingOnTheOccupant
