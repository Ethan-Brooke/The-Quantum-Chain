/-
name: APFSib_finitely_many_marks_come_round_the_modulator_in_a_loop_of_five_crosses_after_twenty_steps_and_a_completed_runs_bill_over_the_whole_is_how_often_two_readings_are_alike
title: Finitely many marks come round, the modulator in a loop of five crosses after twenty steps, and a completed run's bill over the whole is how often two readings are alike
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, three packets on chance, Closet 81079bedc, 97ebe3d91 and d076520d4, 22 December 2026, on the author's words to him of 16:56, "I do read it that way",
 17:44, "we have that or can prove it - the answer that pays nothing", and 17:55, "derive that answers have chances"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. in_the_long_run: in a sequence that comes round, the share of the first N places that are o tends to its number in one round over the round's length.
 2. come_round: marks, each drawn exactly when nothing it reads is drawn, finitely many and run by themselves, are drawn again as they were.
 3. it_is_the_modulator, the_modulator_comes_round: Spencer-Brown's eight marks knocked by a loop of five crosses come round in twenty steps and no fewer; at the four settled
    moments the two outputs read each of their four ways once.
 4. a_bill_is_a_how_often: for two readings knocked together, how often one listed output of each ring reads alike in a round, over the rings, is the completed run's bill over a whole bill.
note: 4 is of a single run between two readings, and not of merged runs. None of the conditions on chances is used here. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_MarksThatRunByThemselvesTheirAnswersAndTheModulatorKnockedByALoopOfFiveCrosses
import Theorems.Thm_APFSib_from_an_answer_to_which_no_run_leads_has_nought_with_the_other_conditions_an_answer_of_share_nought_has_nought
import Definitions.Def_APFSib_WhatIsAskedOfChancesAndOfLikelierWithNoRunInPlaceOfNought

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Topology

section sequences

variable {α : Type*} [DecidableEq α]

theorem comings_succ (x : ℕ → α) (o : α) (N : ℕ) : comings x o (N + 1) = comings x o N + if x N = o then 1 else 0 := by
  unfold comings
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- **41. In the long run.** From `a` on, let a sequence come round every `p` steps. Then the share of the first `N` that are `o` comes as
near as asked to the comings of `o` in one round, over the length of the round. -/
theorem in_the_long_run (x : ℕ → α) (a p : ℕ) (hp : 1 ≤ p) (round : ∀ t, a ≤ t → x (t + p) = x t) (o : α) :
    Filter.Tendsto (fun N : ℕ => (comings x o N : ℝ) / N) Filter.atTop (𝓝 (((comings x o (a + p) - comings x o a : ℕ) : ℝ) / p)) := by
  have mono : comings x o a ≤ comings x o (a + p) := by
    unfold comings
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.le_add_right _ _)))
  let K : ℕ := comings x o (a + p) - comings x o a
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp
  have more : ∀ N, a ≤ N → comings x o (N + p) = comings x o N + K := fun N hN => by
    induction N, hN using Nat.le_induction with
    | base => simp only [K]; omega
    | succ N hN ih => rw [show N + 1 + p = N + p + 1 by ring, comings_succ, comings_succ, ih, round N hN]; ring
  let d : ℕ → ℝ := fun N => (comings x o N : ℝ) - N * (K / p)
  have dp : ∀ N, a ≤ N → d (N + p) = d N := fun N hN => by
    simp only [d]; rw [more N hN]; push_cast; field_simp; ring
  let B : ℝ := ∑ i ∈ Finset.range (a + p), |d i|
  have bound : ∀ N, |d N| ≤ B := fun N => by
    induction N using Nat.strong_induction_on with
    | _ N ih =>
        by_cases h : N < a + p
        · exact Finset.single_le_sum (f := fun i => |d i|) (fun i _ => abs_nonneg _) (Finset.mem_range.2 h)
        · have : N = (N - p) + p := by omega
          rw [this, dp _ (by omega)]; exact ih _ (by omega)
  have zero : Filter.Tendsto (fun N : ℕ => (comings x o N : ℝ) / N - K / p) Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat B)
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have N0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Real.norm_eq_abs, show (comings x o N : ℝ) / N - K / p = d N / N by simp only [d]; field_simp, abs_div, abs_of_pos N0]
    exact div_le_div_of_nonneg_right (bound N) N0.le
  have := zero.add_const ((K : ℝ) / p)
  simpa using this

end sequences

namespace Marks

variable {k : ℕ} (m : Marks k)

/-- **42. They come round.** Finitely many marks, run by themselves, are drawn again as they were. -/
theorem come_round : ∃ a p : ℕ, 1 ≤ p ∧ ∀ t, a ≤ t → m.drawnAt (t + p) = m.drawnAt t := by
  have := m.fin
  have := m.dec
  obtain ⟨i, j, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite m.drawnAt
  have key : ∀ i j, i < j → m.drawnAt i = m.drawnAt j → ∃ a p : ℕ, 1 ≤ p ∧ ∀ t, a ≤ t → m.drawnAt (t + p) = m.drawnAt t := fun i j lt e => by
    refine ⟨i, j - i, by omega, fun t ht => ?_⟩
    have s : ∀ q r, m.drawnAt (q + r) = m.next^[q] (m.drawnAt r) := fun q r => Function.iterate_add_apply _ _ _ _
    rw [show t + (j - i) = (t - i) + j by omega, s, ← e, ← s]; congr 1; omega
  rcases lt_or_gt_of_ne ne with h | h
  · exact key i j h e
  · exact key j i h e.symm

end Marks

/-- Its first eight marks are the ledger's modulator, with mark 8 for its knock. -/
theorem it_is_the_modulator (s : Fin 13 → Bool) (i : Fin 8) :
    theModulator.next s (i.castLE (by norm_num)) = LawsOfForm.eightStep (s 8) (fun j => s (j.castLE (by norm_num))) i := by
  fin_cases i <;> simp [Marks.next, theModulator, LawsOfForm.eightStep, LawsOfForm.nor2]

theorem the_round_goes_on : ∀ t : Fin 20, theModulator.next (round20 t) = round20 (t + 1) := by
  intro t; funext i
  revert t i
  show ∀ (t : Fin 20) (i : Fin 13), (!((![[8, 7], [0, 2], [0, 3], [2, 4], [8, 6], [4, 3], [1, 7], [6, 5], [12], [8], [9], [10], [11]] : Fin 13 → List (Fin 13)) i).any (round20 t)) = round20 (t + 1) i
  decide +kernel

theorem drawn_on_the_round (t : ℕ) : theModulator.drawnAt t = round20 ⟨t % 20, Nat.mod_lt _ (by norm_num)⟩ := by
  induction t with
  | zero => show (![false, true, false, true, false, false, false, true, true, false, true, false, true] : Fin 13 → Bool) = _; decide +kernel
  | succ t ih =>
      have s : theModulator.drawnAt (t + 1) = theModulator.next (theModulator.drawnAt t) := Function.iterate_succ_apply' _ _ _
      rw [s, ih, the_round_goes_on]; congr 1
      apply Fin.ext; simp [Fin.val_add, Nat.add_mod]

/-- **44. The modulator comes round.** Driven by its own feedback, it is drawn as it was after twenty steps, and at no step before. At the
four settled moments of the round, five steps apart, its outputs 2 and 6 read each of their four ways once: a quarter turn at each knock.
So each output is drawn at two of the four. -/
theorem the_modulator_comes_round : theModulator.drawnAt 20 = theModulator.start ∧
    (∀ t, 0 < t → t < 20 → theModulator.drawnAt t ≠ theModulator.start) ∧
    (round20 0 2, round20 0 6) = (false, false) ∧ (round20 5 2, round20 5 6) = (true, false) ∧
    (round20 10 2, round20 10 6) = (true, true) ∧ (round20 15 2, round20 15 6) = (false, true) := by
  have z : theModulator.start = round20 0 := drawn_on_the_round 0
  refine ⟨by rw [drawn_on_the_round, z]; rfl, fun t t0 t1 e => ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  rw [drawn_on_the_round, z] at e
  have : ∀ t : Fin 20, t ≠ 0 → round20 t ≠ round20 0 := by decide +kernel
  refine this _ (fun q => ?_) e
  have := congrArg Fin.val q
  simp only [Fin.val_zero] at this
  rw [Nat.mod_eq_of_lt t1] at this; omega

/-- The knock comes round in four. -/
theorem four_knocks {n : ℕ} (o : Outs n) : cknock (cknock (cknock (cknock o))) = o := by
  funext i; obtain ⟨r, b⟩ := i; cases b <;> simp [cknock]

/-- **45. A bill is a how often.** Let two readings be knocked together, round and round. Take any one listed output of each ring. How
often it reads alike in one round, over the rings, is what the completed run between the two pays, over a whole bill. -/
theorem a_bill_is_a_how_often {n : ℕ} (hn : 1 ≤ n) (eps : ℝ) (h0 : 0 < eps) (l : List (Hold n)) (e p : Outs n) (t : Tests l e) (b : Fin n → Bool) :
    (∀ r, (((Finset.range 4).filter fun q => cknock^[q] e (r, b r) = cknock^[q] p (r, b r)).card : ℝ) / 4 = (alikeOn e p r : ℝ) / 2) ∧
    eps * (marked (doneTo l p)).card / (eps * (2 * n)) = (∑ r, (((Finset.range 4).filter fun q => cknock^[q] e (r, b r) = cknock^[q] p (r, b r)).card : ℝ) / 4) / n := by
  have one : ∀ r, (((Finset.range 4).filter fun q => cknock^[q] e (r, b r) = cknock^[q] p (r, b r)).card : ℝ) / 4 = (alikeOn e p r : ℝ) / 2 := fun r => by
    have : ((Finset.range 4).filter fun q => cknock^[q] e (r, b r) = cknock^[q] p (r, b r)).card = 2 * alikeOn e p r := by
      unfold alikeOn
      rw [Finset.card_filter, Finset.card_filter]
      simp only [Fintype.sum_bool, Finset.sum_range_succ, Finset.sum_range_zero]
      cases b r <;> cases h1 : e (r, false) <;> cases h2 : e (r, true) <;> cases h3 : p (r, false) <;> cases h4 : p (r, true) <;>
        simp [Function.iterate_succ, cknock, h1, h2, h3, h4]
    rw [this]; push_cast; ring
  refine ⟨one, ?_⟩
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have all : (marked (doneTo l p)).card = ∑ r, alikeOn e p r := by
    rw [what_reads_marked_at_the_end l e p t]
    unfold alike alikeOn
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun r _ => (Finset.card_filter _ _).symm
  rw [Finset.sum_congr rfl fun r _ => one r, ← Finset.sum_div, ← Nat.cast_sum, ← all]
  field_simp

end APFSib.ClosingOnTheOccupant
