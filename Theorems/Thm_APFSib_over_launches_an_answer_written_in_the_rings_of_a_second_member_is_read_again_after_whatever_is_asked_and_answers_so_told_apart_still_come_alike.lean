/-
name: APFSib_over_launches_an_answer_written_in_the_rings_of_a_second_member_is_read_again_after_whatever_is_asked_and_answers_so_told_apart_still_come_alike
title: Over launches, an answer written in the rings of a second member is read again after whatever is asked, and answers so told apart still come alike
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the final pieces, Closet 81a62968e, 22 December 2026, on the author's word to him of 20:09, "Derive the final pieces"; research, carried under record 196.
 Definitions are placed apart from theorems. One bound letter is renamed, as the gate asks. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. written_and_read_again: with each run of an answer the rings of a second member are exchanged once. After any later asking of the first member, the rings read say the same answer: any
    other has share nought, and what was asked in between has the share it has with no writing.
 2. told_apart_and_still_alike: by the five lines, two answers whose ways come to the same come as often as each other while the rings tell them apart.
note: Said of the account over launches. No single launch is exhibited that keeps its answer with the whole bill, which is what Auditor 295 asks for. That the installed sentences speak of a how often is a reading, and is not ruled. No probability rule is derived from the inputs. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AnAnswerWrittenByAnExchangeOfRingsAndTheRingsExchangedBack
import Theorems.Thm_APFSib_the_fourth_power_keeps_the_four_lines_of_one_trial_and_is_not_the_trace_rule_so_the_line_on_later_askings_shuts_it_out
import Theorems.Thm_APFSib_five_lines_on_how_often_an_answer_comes_each_set_beside_an_installed_sentence_give_the_trace_rule_where_two_idle_members_can_be_held_beside
import Definitions.Def_APFSib_TheFourthPowerMadeToSumToOne
import Definitions.Def_APFSib_FiveLinesOnHowOftenAnAnswerComesFourOfOneTrialAndOneThatSetsTwoTrialsSideBySide

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable {k j n : ℕ} (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

include heps hT in
/-- **82. An answer can be written in a ring, and read again.** Ask, and write the answer in the rings of a second member. Then ask of the first whatever you
like, or nothing. Then read which ring. The ring always says the answer that came: any other has no share. And what was asked in between has the share that it
has with no writing. -/
theorem written_and_read_again (P : Prep n) (M : Full eps (T n) k) (R : Later eps (T n) k j) (z : Fin k) : ∃ Q : Prep k, ∃ read : Full eps (T k) k,
    ∀ o x r, (((M.written eps heps T hT z).andThen eps heps (T (n * k)) (hT _) (Later.alongside eps heps T hT k R)).andThen eps heps (T (n * k)) (hT _)
        (read.onTheSecond eps heps T hT n (k * j))).of eps (T (n * k)) (besideIt P Q) (finProdFinEquiv (finProdFinEquiv (o, x), r)) =
      if r = o then (M.andThen eps heps (T n) (hT n) R).of eps (T n) P (finProdFinEquiv (o, x)) else 0 := by
  obtain ⟨Q, hQ⟩ := at_one_ring z
  obtain ⟨read, hr⟩ := which_ring_is_it eps heps T hT k
  refine ⟨Q, read, fun o x r => ?_⟩
  have e1 : ∀ l : ℕ, does 1 ([[]] : Branch l) = 1 := fun l => by simp [does, runNum, ract]
  rw [of_vec eps heps (T (n * k)) (hT _), left_by_both, left_by_both]
  have w : does ((read.onTheSecond eps heps T hT n (k * j))).L ((read.onTheSecond eps heps T hT n (k * j)).S (finProdFinEquiv (o, x)) r) *ᵥ
      (does (Later.alongside eps heps T hT k R).L ((Later.alongside eps heps T hT k R).S o x) *ᵥ
        (does (M.written eps heps T hT z).L ((M.written eps heps T hT z).S o) *ᵥ famNum (besideIt P Q).1)) =
      both (does R.L (R.S o x) * does M.L (M.S o)) (Matrix.single r r 1 * APFOccupant.RingWords.P (Equiv.swap z o)) *ᵥ famNum (besideIt P Q).1 := by
    show does (1 * read.L) (branchOfBoth [[]] (read.S r)) *ᵥ (does (R.L * 1) (branchOfBoth (R.S o x) [[]]) *ᵥ (does (M.L * 1) (branchOfBoth (M.S o) [[RMove.exch (Equiv.swap z o)]]) *ᵥ _)) = _
    rw [does_both, does_both, does_both, e1, e1, exchange_does, hr, mulVec_mulVec, mulVec_mulVec, both_mul, both_mul]; simp only [one_mul, mul_one]
  have reg : (Matrix.single r r (1 : ℂ) * APFOccupant.RingWords.P (Equiv.swap z o)) *ᵥ famNum Q.1 = fun y => if y = r ∧ r = o then 2 else 0 := by
    rw [← mulVec_mulVec]
    have a : APFOccupant.RingWords.P (Equiv.swap z o) *ᵥ famNum Q.1 = fun y => if y = o then 2 else 0 := by
      funext y
      rw [mulVec, dotProduct, Finset.sum_eq_single (Equiv.swap z o y) (fun b _ hb => by simp [APFOccupant.RingWords.P, hb]) (by simp), hQ]
      simp only [APFOccupant.RingWords.P, of_apply, if_true, one_mul]
      refine if_congr ?_ rfl rfl
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    rw [a]; funext y
    simp only [mulVec, dotProduct, Matrix.single_apply]
    by_cases y' : y = r
    · subst y'
      rw [Finset.sum_eq_single y (fun b _ hb => by rw [if_neg fun h => hb h.2.symm, zero_mul]) (by simp)]; simp
    · rw [Finset.sum_eq_zero fun b _ => by rw [if_neg fun h => y' h.1.symm, zero_mul], if_neg fun h => y' h.1]
  rw [w, size_beside, reg]
  have den := size_beside P Q 1 1
  rw [both_ones] at den; simp only [one_mulVec] at den
  rw [den, hQ, of_vec eps heps (T n) (hT n), left_by_both, mulVec_mulVec]
  have q : star (fun r : Fin k => if r = z then (2 : ℂ) else 0) ⬝ᵥ (fun r => if r = z then (2 : ℂ) else 0) = ((4 : ℝ) : ℂ) := by
    rw [dotProduct, Finset.sum_eq_single z (fun b _ hb => by simp [hb]) (by simp)]; simp; norm_num
  by_cases ro : r = o
  · have q' : star (fun y : Fin k => if y = r ∧ r = o then (2 : ℂ) else 0) ⬝ᵥ (fun y => if y = r ∧ r = o then (2 : ℂ) else 0) = ((4 : ℝ) : ℂ) := by
      rw [dotProduct, Finset.sum_eq_single r (fun b _ hb => by simp [hb]) (by simp)]; simp [ro]; norm_num
    rw [q, q', if_pos ro, Complex.re_mul_ofReal, Complex.re_mul_ofReal, mul_div_mul_right _ _ (by norm_num)]
  · simp [ro]

/-- What the asking and the writing leave. -/
theorem left_when_written (P : Prep n) (Q : Prep k) (M : Full eps (T n) k) (z o : Fin k) :
    does (M.written eps heps T hT z).L ((M.written eps heps T hT z).S o) *ᵥ famNum (besideIt P Q).1 =
      both (does M.L (M.S o)) (APFOccupant.RingWords.P (Equiv.swap z o)) *ᵥ famNum (besideIt P Q).1 := by
  show does (M.L * 1) (branchOfBoth (M.S o) [[RMove.exch (Equiv.swap z o)]]) *ᵥ _ = _
  rw [does_both, exchange_does]

include heps hT in
/-- **83. Told apart, and still alike.** Let two answers' ways come to one and the same thing, and let each answer be written in the rings of a second member. Then the
rings tell the two apart (82), so they are not one. And each still comes as often as the other: for the rings could be exchanged back afterwards, and what is done afterwards does not
reach back. -/
theorem told_apart_and_still_alike {H : ∀ k g : ℕ, Prep g → Full eps (T g) k → Fin k → ℝ} (h : AsTheInputsSay eps heps T hT H) (P : Prep n) (Q : Prep k)
    (M : Full eps (T n) k) (z o o' : Fin k) (e : does M.L (M.S o) *ᵥ famNum P.1 = does M.L (M.S o') *ᵥ famNum P.1) :
    H k (n * k) (besideIt P Q) (M.written eps heps T hT z) o = H k (n * k) (besideIt P Q) (M.written eps heps T hT z) o' := by
  have twice : ∀ y : Fin k, APFOccupant.RingWords.P (Equiv.swap z y) * APFOccupant.RingWords.P (Equiv.swap z y) = 1 := fun y => by
    ext a b
    rw [mul_apply, one_apply, Finset.sum_eq_single (Equiv.swap z y a) (fun c _ hc => by simp [APFOccupant.RingWords.P, hc]) (by simp)]
    simp [APFOccupant.RingWords.P, eq_comm]
  have back : ∀ y, does ((M.written eps heps T hT z).andThen eps heps (T (n * k)) (hT _) (exchangeBack eps heps T hT n z)).L
      (((M.written eps heps T hT z).andThen eps heps (T (n * k)) (hT _) (exchangeBack eps heps T hT n z)).S (finProdFinEquiv (y, 0))) *ᵥ famNum (besideIt P Q).1 =
        both (does M.L (M.S y)) 1 *ᵥ famNum (besideIt P Q).1 := fun y => by
    rw [left_by_both, left_when_written]
    show does (1 * 1) (branchOfBoth [[]] [[RMove.exch (Equiv.swap z y)]]) *ᵥ _ = _
    have e1 : does 1 ([[]] : Branch n) = 1 := by simp [does, runNum, ract]
    rw [does_both, e1, exchange_does, mulVec_mulVec, both_mul, one_mul, twice]
  have two := h.toReadInTheTrial.alike eps T _ _ (besideIt P Q) _ (finProdFinEquiv (o, 0)) (finProdFinEquiv (o', 0)) (by
    rw [back, back]
    funext r
    obtain ⟨⟨i, a⟩, rfl⟩ := ringAt.surjective r
    rw [beside_num, beside_num, e])
  rw [h.stays _ _ _ _ _ (exchangeBack eps heps T hT n z) o, h.stays _ _ _ _ _ (exchangeBack eps heps T hT n z) o', Fin.sum_univ_one, Fin.sum_univ_one]
  exact two

end APFSib.ClosingOnTheOccupant
