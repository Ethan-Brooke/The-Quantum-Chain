/-
name: APFSib_with_a_further_condition_on_a_member_held_beside_the_chances_are_the_shares_by_counting_rings_with_each_question_that_is_summed_of_one_branch
title: With a further condition on a member held beside, the chances are the shares by counting rings, with each question that is summed of one branch
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, equal shares and equal chances, Closet b9420d2c0 and a0afe6743, 22 December 2026, on the author's words to him of 16:35, "So one sentence left to born?",
 and 16:45, "There is a proof for this - check math lit."; research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 For numbers given to states and questions of members of every number of rings, meeting the conditions of `FactsBeside`.
 1. counted_on_rings: each number is the question's share of whole bills.
 2. the_shares_are_such_chances: the shares meet the conditions.
note: The questions it sums over are of one branch each. The change that makes a state afresh, used through `Facts`, keeps separate branches (Auditor 292). The conditions on chances are hypotheses. No input gives them (Auditor 292), and no probability rule is derived. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_WhatIsAskedOfChancesWhenAnotherMemberIsHeldBeside
import Theorems.Thm_APFSib_rings_that_all_read_alike_are_counted_by_one_branch_that_keeps_some_of_them_and_doing_nothing_returns_the_whole
import Theorems.Thm_APFSib_any_state_of_the_fragment_is_made_afresh_from_any_other_by_one_change_of_the_fragment
import Theorems.Thm_APFSib_the_share_of_a_question_after_a_change_is_the_share_of_the_change_and_the_question_run_together
import Theorems.Thm_APFSib_from_two_conditions_on_chances_one_of_bills_and_one_of_runs_questions_with_equal_shares_have_equal_chances_and_with_sums_of_one_the_chances_are_the_shares
import Definitions.Def_APFSib_RingsThatAllReadAlikeAndTheQuestionThatDoesNothing
import Definitions.Def_APFSib_TheStateThatAChangeMakes
import Definitions.Def_APFSib_AChangeAndThenAQuestionAsOneQuestionAndWhatIsAskedOfChancesThatAreFactsOfTheBills

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

/-- **27. The chances are the shares, and no lots are drawn.** Every question asked together here is one branch. -/
theorem counted_on_rings (chance : ∀ g : ℕ, Kept g → Question eps (T g) → ℝ) (h : FactsBeside eps heps T hT chance)
    (m : ℕ) (F : Kept m) (q : Question eps (T m)) : chance m F q = share eps (T m) q.N q.L q.E F.1 := by
  classical
  obtain ⟨a, b, hb, hab, e⟩ := every_share_is_a_fraction eps heps (T m) (hT m) q F
  have b0 : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  let f := allAlike b hb
  -- one branch for each set of rings
  choose S hS using keeps_some_rings b
  have read : ∀ s : Fin b → Bool, share eps (T b) 1 2 [S s] f.1 = ((Finset.univ.filter fun i => s i = true).card : ℝ) / b := fun s => by
    rw [(the_share_is_a_trace eps heps (T b) (hT b) 1 2 le_rfl (by norm_num) _ f).1, hS, allAlike_reads b hb]
    rw [Finset.sum_boole, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  let one : Fin b → Fin b → Bool := fun i j => decide (j = i)
  have readOne : ∀ i, share eps (T b) 1 2 [S (one i)] f.1 = 1 / b := fun i => by
    rw [read, show (Finset.univ.filter fun j => one i j = true) = {i} by ext j; simp [one], Finset.card_singleton]; simp
  -- a set of rings, and beside it each ring that is not in it; together they are every ring once
  have ask : ∀ s : Fin b → Bool, ∀ G : Kept b, ∑ o : Fin (b + 1), share eps (T b) 1 2 [(Fin.cons (S s) fun i => if s i then S (fun _ => false) else S (one i) : Fin (b + 1) → Branch b) o] G.1 = 1 := by
    intro s G
    have hN : (1 : ℕ) ≤ 1 := le_rfl
    have hL : (1 : ℕ) ≤ 2 := by norm_num
    simp only [fun o => (the_share_is_a_trace eps heps (T b) (hT b) 1 2 hN hL
      [(Fin.cons (S s) fun i => if s i then S (fun _ => false) else S (one i) : Fin (b + 1) → Branch b) o] G).1]
    rw [← Complex.re_sum, ← trace_sum, ← Finset.mul_sum, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have : backOf 1 2 [S s] + ∑ i, backOf 1 2 [if s i then S (fun _ => false) else S (one i)] = 1 := by
      have each : ∀ i, backOf 1 2 [if s i then S (fun _ => false) else S (one i)] = diagonal fun j => if j = i then (if s i then (0 : ℂ) else 1) else 0 := fun i => by
        by_cases hi : s i
        · rw [if_pos hi, hS]; congr 1; funext j; simp [hi]
        · rw [if_neg hi, hS]; congr 1; funext j; by_cases hj : j = i <;> simp [one, hj, hi]
      ext x y
      rw [Matrix.add_apply, Matrix.sum_apply, hS]
      simp only [each, diagonal_apply, one_apply]
      by_cases xy : x = y
      · subst xy; simp only [if_true, Finset.sum_ite_eq, Finset.mem_univ]; split_ifs <;> simp
      · simp [xy]
    rw [this, mul_one, rho_trace G, Complex.one_re]
  let M : (Fin b → Bool) → Asked eps (T b) := fun s =>
    ⟨b + 1, 1, 2, fun o => [(Fin.cons (S s) fun i => if s i then S (fun _ => false) else S (one i) : Fin (b + 1) → Branch b) o], le_rfl, by norm_num, ask s⟩
  have same := fun g (F : Kept g) (q q' : Question eps (T g)) => equal_shares_are_equally_likely eps heps (T g) (hT g) (chance g) (h.facts g) F q q'
  let Q : (Fin b → Bool) → Question eps (T b) := fun s => part eps heps (T b) (hT b) (M s) (0 : Fin (b + 1))
  have Qs : ∀ s, share eps (T b) (Q s).N (Q s).L (Q s).E f.1 = ((Finset.univ.filter fun i => s i = true).card : ℝ) / b := fun s => read s
  let c1 := chance b f (Q (one ⟨0, hb⟩))
  let c0 := chance b f (Q fun _ => false)
  have sum : ∀ s, chance b f (Q s) + ∑ i, (if s i then c0 else c1) = 1 := fun s => by
    have t := h.together b f (M s)
    rw [show (∑ o, chance b f (part eps heps (T b) (hT b) (M s) o)) = ∑ o : Fin (b + 1), chance b f (part eps heps (T b) (hT b) (M s) o) from rfl, Fin.sum_univ_succ] at t
    rw [← t]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · refine same b f _ _ ?_
      show share eps (T b) 1 2 [S fun _ => false] f.1 = share eps (T b) 1 2 [if s i then S (fun _ => false) else S (one i)] f.1
      rw [if_pos hi]
    · refine same b f _ _ ?_
      show share eps (T b) 1 2 [S (one ⟨0, hb⟩)] f.1 = share eps (T b) 1 2 [if s i then S (fun _ => false) else S (one i)] f.1
      rw [if_neg hi, readOne, readOne]
  -- the rings alone, each once: so each has its share, and the empty question has nought
  have rings1 : b * c1 = 1 := by
    have alone1 : ∀ G : Kept b, ∑ i : Fin b, share eps (T b) 1 2 [S (one i)] G.1 = 1 := fun G => by
      simp only [fun i => (the_share_is_a_trace eps heps (T b) (hT b) 1 2 le_rfl (by norm_num) [S (one i)] G).1]
      rw [← Complex.re_sum, ← trace_sum, ← Finset.mul_sum]
      have : ∑ i, backOf 1 2 [S (one i)] = 1 := by
        ext x y
        rw [Matrix.sum_apply]
        simp only [hS, one, diagonal_apply, one_apply]
        by_cases xy : x = y
        · subst xy; simp
        · simp [xy]
      rw [this, mul_one, rho_trace G, Complex.one_re]
    let M1 : Asked eps (T b) := ⟨b, 1, 2, fun i => [S (one i)], le_rfl, by norm_num, alone1⟩
    have t := h.together b f M1
    rw [show (∑ o, chance b f (part eps heps (T b) (hT b) M1 o)) = ∑ o : Fin b, chance b f (part eps heps (T b) (hT b) M1 o) from rfl,
      Finset.sum_congr rfl fun i _ => same b f (part eps heps (T b) (hT b) M1 i) (Q (one ⟨0, hb⟩)) (by
        show share eps (T b) 1 2 [S (one i)] f.1 = share eps (T b) 1 2 [S (one ⟨0, hb⟩)] f.1
        rw [readOne, readOne]), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at t
    exact t
  have none0 : c0 = 0 := by have := sum fun _ => false; simp at this; linarith
  -- `a` of the `b` rings
  let s : Fin b → Bool := fun i => decide ((i : ℕ) < a)
  have card : (Finset.univ.filter fun i => s i = true).card = a := by
    have : (Finset.univ.filter fun i : Fin b => s i = true) = Finset.univ.filter fun i : Fin b => (i : ℕ) < a := by ext i; simp [s]
    rw [this, Fin.card_filter_val_lt, min_eq_right hab]
  have some : chance b f (Q s) = a / b := by
    have t := sum s
    rw [none0, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul] at t
    have c : ((Finset.univ.filter fun i => ¬s i = true).card : ℝ) = b - a := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b))) (fun i => s i = true)
      rw [card, Finset.card_univ, Fintype.card_fin] at this
      have : ((a + (Finset.univ.filter fun i => ¬s i = true).card : ℕ) : ℝ) = b := by rw [this]
      push_cast at this; linarith
    rw [c] at t
    have c1b : c1 = 1 / b := by field_simp; linarith
    rw [c1b] at t; field_simp at t ⊢; linarith
  -- the member beside the rings: both questions have one share, so one chance
  have both1 := shares_of_each_multiply eps heps T hT q (whole eps T b fun F => (whole_share eps heps T hT b F).le) F f
  have both2 := shares_of_each_multiply eps heps T hT (whole eps T m fun F => (whole_share eps heps T hT m F).le) (Q s) F f
  have eq := same (m * b) ⟨pairsKept F.1 f.1, (a_state_of_each_is_a_state_of_both F f).1⟩
    (questionOfBoth eps heps T hT q (whole eps T b fun F => (whole_share eps heps T hT b F).le))
    (questionOfBoth eps heps T hT (whole eps T m fun F => (whole_share eps heps T hT m F).le) (Q s))
    (by
      refine both1.trans (Eq.trans ?_ both2.symm)
      show share eps (T m) q.N q.L q.E F.1 * share eps (T b) 1 1 [[[]]] f.1 = share eps (T m) 1 1 [[[]]] F.1 * share eps (T b) (Q s).N (Q s).L (Q s).E f.1
      rw [whole_share eps heps T hT b f, whole_share eps heps T hT m F, mul_one, one_mul, e, Qs, card])
  rw [h.first, h.second, some] at eq
  rw [eq, e]

/-- **28. And the shares are such chances,** so nothing above is asked in vain. -/
theorem the_shares_are_such_chances : FactsBeside eps heps T hT fun g F q => share eps (T g) q.N q.L q.E F.1 where
  facts g := ((chances_that_are_facts_are_the_shares eps heps (T g) (hT g) _).2 fun _ _ => rfl).1
  together _ F M := M.all F
  first m n F G q := by
    refine (shares_of_each_multiply eps heps T hT q (whole eps T n fun F => (whole_share eps heps T hT n F).le) F G).trans ?_
    show share eps (T m) q.N q.L q.E F.1 * share eps (T n) 1 1 [[[]]] G.1 = _
    rw [whole_share eps heps T hT n G, mul_one]
  second m n F G q := by
    refine (shares_of_each_multiply eps heps T hT (whole eps T m fun F => (whole_share eps heps T hT m F).le) q F G).trans ?_
    show share eps (T m) 1 1 [[[]]] F.1 * share eps (T n) q.N q.L q.E G.1 = _
    rw [whole_share eps heps T hT m F, one_mul]

end APFSib.ClosingOnTheOccupant
