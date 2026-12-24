/-
name: APFSib_the_fourth_power_keeps_the_four_lines_of_one_trial_and_is_not_the_trace_rule_so_the_line_on_later_askings_shuts_it_out
title: The fourth power keeps the four lines of one trial and is not the trace rule, so the line on later askings shuts it out
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the final pieces, Closet 81a62968e, 22 December 2026, on the author's word to him of 20:09, "Derive the final pieces"; research, carried under record 196.
 Definitions are placed apart from theorems. One bound letter is renamed, as the gate asks. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. which_ring_is_it: there is an asking that tells which ring.
 2. only_the_staying_shuts_out_the_fourth_power: the square of each share, made to sum to one, keeps `net`, `names`, `noRun` and `one`, and on two rings it is not the share.
note: A control on the fifth line. That the installed sentences speak of a how often is a reading, and is not ruled. No probability rule is derived from the inputs. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheFourthPowerMadeToSumToOne
import Theorems.Thm_APFSib_five_lines_on_how_often_an_answer_comes_each_set_beside_an_installed_sentence_give_the_trace_rule_where_two_idle_members_can_be_held_beside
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

/-- A preparation whose ways come to nothing but at one ring. -/
theorem at_one_ring (z : Fin n) : ∃ Q : Prep n, famNum Q.1 = fun r => if r = z then (2 : ℂ) else 0 := by
  obtain ⟨P, hP⟩ := every_doubled_number_is_a_familys (fun r => if r = z then (1 : GaussianInt) else 0)
  have e : famNum P = fun r => if r = z then (2 : ℂ) else 0 := hP.trans (funext fun r => by split_ifs <;> simp)
  exact ⟨⟨P, fun h => by have := congrFun (e.symm.trans h) z; simp at this⟩, e⟩

include heps hT in
/-- Which ring. -/
theorem which_ring_is_it (n : ℕ) : ∃ W : Full eps (T n) n, ∀ r, does W.L (W.S r) = Matrix.single r r (1 : ℂ) := by
  obtain ⟨L, hL, S, hS⟩ := branches_that_do (n := n) (fun r : Fin n => Matrix.single r r (1 : ℂ)) fun r x y => by
    rw [Matrix.single_apply]; split_ifs; exacts [ratParts.one_mem, ratParts.zero_mem]
  refine ⟨⟨L, S, hL, (all_iff eps heps (T n) (hT n) L hL S).2 ?_⟩, hS⟩
  simp only [hS, Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one]
  ext x y
  rw [Matrix.sum_apply, one_apply]
  simp only [Matrix.single_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]; exact Finset.sum_eq_zero fun r _ => if_neg fun ⟨p, q⟩ => h (p.symm.trans q)

include heps hT in
/-- **81. The fourth power keeps every line that speaks of one trial.** It reads only what the ways come to, it does not mind names, it gives nought where no run leads, and
it sums to one. And it is not the trace rule. So what shuts it out is the fifth line alone, that a kept record stays drawn. The look need not be asked. -/
theorem only_the_staying_shuts_out_the_fourth_power : ReadInTheTrial eps T (fourth eps T) ∧
    (∃ (P : Prep 2) (M : Full eps (T 2) 2) (o : Fin 2), fourth eps T 2 2 P M o ≠ M.of eps (T 2) P o) := by
  have w := (one_and_only_one eps heps T hT fun _ g P M => M.of eps (T g) P).2 fun _ _ _ _ _ => rfl
  refine ⟨⟨fun k g P M M' e => ?_, fun k g P M s o => ?_, fun k g P M o e => ?_, fun k g P M => ?_⟩, ?_⟩
  · have := w.1.net k g P M M' e
    funext o; simp only [fourth]; simp only [this]
  · have a := fun o => w.1.names k g P M s o
    simp only [fourth]; simp only [a]
    rw [Equiv.sum_comp s fun o => M.of eps (T g) P o ^ 2]
  · have a : M.of eps (T g) P o = 0 := w.1.noRun k g P M o e
    simp [fourth, a]
  · have one : ∑ o, M.of eps (T g) P o = 1 := M.all (alone P)
    have ne : ∑ o, M.of eps (T g) P o ^ 2 ≠ 0 := fun z => by
      have z0 := (Finset.sum_eq_zero_iff_of_nonneg fun o _ => sq_nonneg (M.of eps (T g) P o)).1 z
      rw [Finset.sum_eq_zero fun o ho => pow_eq_zero_iff (two_ne_zero) |>.1 (z0 o ho)] at one
      exact zero_ne_one one
    simp only [fourth]
    rw [← Finset.sum_div, div_self ne]
  · obtain ⟨P, hP⟩ := every_doubled_number_is_a_familys (fun r : Fin 2 => if r = 0 then (2 : GaussianInt) else 1)
    have two : GaussianInt.toComplex 2 = 2 := map_ofNat _ 2
    have e0 : famNum P 0 = 4 := by rw [hP]; simp [two]; norm_num
    have e1 : famNum P 1 = 2 := by rw [hP]; simp
    obtain ⟨W, hW⟩ := which_ring_is_it eps heps T hT 2
    have Pn : famNum P ≠ 0 := fun z => by have := congrFun z 1; rw [e1] at this; simp at this
    have size : ∀ r, W.of eps (T 2) ⟨P, Pn⟩ r = if r = 0 then 4 / 5 else 1 / 5 := fun r => by
      rw [of_vec eps heps (T 2) (hT 2), hW]
      fin_cases r <;> simp [mulVec, dotProduct, Fin.sum_univ_two, Matrix.single_apply, e0, e1] <;> norm_num
    refine ⟨⟨P, Pn⟩, W, 0, ?_⟩
    simp only [fourth, Fin.sum_univ_two, size]
    norm_num

theorem exchange_does (σ : Equiv.Perm (Fin n)) : does 1 ([[RMove.exch σ]] : Branch n) = APFOccupant.RingWords.P σ := by simp [does, runNum, ract, rmat]

theorem exchange_turns (σ : Equiv.Perm (Fin n)) : (APFOccupant.RingWords.P σ)ᴴ * APFOccupant.RingWords.P σ = 1 := by
  ext x y
  rw [mul_apply, one_apply, ← Equiv.sum_comp σ.symm]
  simp only [conjTranspose_apply, APFOccupant.RingWords.P, of_apply, Equiv.apply_symm_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]; exact Finset.sum_eq_zero fun r _ => by
      by_cases a : x = r
      · subst a; rw [if_neg (Ne.symm h)]; simp
      · rw [if_neg a]; simp

end APFSib.ClosingOnTheOccupant
