/-
name: APFSib_every_answer_read_off_finitely_many_marks_comes_a_fixed_fraction_of_the_time_and_the_fractions_sum_to_one
title: Every answer read off finitely many marks comes a fixed fraction of the time, and the fractions sum to one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, three packets on chance, Closet 81079bedc, 97ebe3d91 and d076520d4, 22 December 2026, on the author's words to him of 16:56, "I do read it that way",
 17:44, "we have that or can prove it - the answer that pays nothing", and 17:55, "derive that answers have chances"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 every_answer_has_a_how_often: the long run of each answer's comings is there, is a whole number over the length of a round, is nought or more, and all together they make one.
note: Said of marks alone. That a trial is run by such marks is not said. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_HowOftenAnAnswerOfMarksComes
import Theorems.Thm_APFSib_finitely_many_marks_come_round_the_modulator_in_a_loop_of_five_crosses_after_twenty_steps_and_a_completed_runs_bill_over_the_whole_is_how_often_two_readings_are_alike
import Theorems.Thm_APFSib_from_an_answer_to_which_no_run_leads_has_nought_with_the_other_conditions_an_answer_of_share_nought_has_nought
import Definitions.Def_APFSib_MarksThatRunByThemselvesTheirAnswersAndTheModulatorKnockedByALoopOfFiveCrosses
import Definitions.Def_APFSib_WhatIsAskedOfChancesAndOfLikelierWithNoRunInPlaceOfNought

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Topology

namespace Marks

variable {k : ℕ} (m : Marks k)

/-- It is the same by any round, for it is the long run. -/
theorem howOften_eq (a p : ℕ) (hp : 1 ≤ p) (round : ∀ t, a ≤ t → m.comes (t + p) = m.comes t) (o : Fin k) :
    m.howOften o = ((comings m.comes o (a + p) - comings m.comes o a : ℕ) : ℝ) / p := by
  have h := m.come_round.choose_spec.choose_spec
  exact tendsto_nhds_unique (in_the_long_run m.comes _ _ h.1 (fun t ht => congrArg m.answer (h.2 t ht)) o) (in_the_long_run m.comes a p hp round o)

/-- **43. Every answer has a how often.** It is the long run of its comings, and it is a fraction: so many comings in a round of so many
steps. All together they make one. Nothing is asked for this but finitely many marks. -/
theorem every_answer_has_a_how_often : (∀ o, Filter.Tendsto (fun N : ℕ => (comings m.comes o N : ℝ) / N) Filter.atTop (𝓝 (m.howOften o))) ∧
    (∃ p : ℕ, 1 ≤ p ∧ ∃ c : Fin k → ℕ, ∑ o, c o = p ∧ ∀ o, m.howOften o = (c o : ℝ) / p) ∧ ∑ o, m.howOften o = 1 ∧ ∀ o, 0 ≤ m.howOften o := by
  obtain ⟨a, p, hp, h⟩ := m.come_round
  have round : ∀ t, a ≤ t → m.comes (t + p) = m.comes t := fun t ht => congrArg m.answer (h t ht)
  have p0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have all : ∀ N, ∑ o, comings m.comes o N = N := fun N => by
    induction N with
    | zero => simp [comings]
    | succ N ih => simp only [comings_succ, Finset.sum_add_distrib, ih]; simp
  have le : ∀ o, comings m.comes o a ≤ comings m.comes o (a + p) := fun o => by
    unfold comings
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.le_add_right _ _)))
  have total : ∑ o, (comings m.comes o (a + p) - comings m.comes o a) = p := by
    have : ∑ o, (comings m.comes o (a + p) - comings m.comes o a) + ∑ o, comings m.comes o a = ∑ o, comings m.comes o (a + p) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => Nat.sub_add_cancel (le o)
    rw [all, all] at this; omega
  refine ⟨fun o => ?_, ⟨p, hp, fun o => comings m.comes o (a + p) - comings m.comes o a, total, fun o => m.howOften_eq a p hp round o⟩, ?_, fun o => ?_⟩
  · rw [m.howOften_eq a p hp round o]; exact in_the_long_run m.comes a p hp round o
  · simp only [m.howOften_eq a p hp round]
    rw [← Finset.sum_div, ← Nat.cast_sum, total, div_self p0]
  · rw [m.howOften_eq a p hp round o]; positivity

/-- An answer that never comes comes nought of the time. -/
theorem howOften_never (o : Fin k) (h : ∀ t, m.comes t ≠ o) : m.howOften o = 0 := by
  obtain ⟨a, p, hp, r⟩ := m.come_round
  rw [m.howOften_eq a p hp (fun t ht => congrArg m.answer (r t ht)) o]
  have : ∀ N, comings m.comes o N = 0 := fun N => Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t _ => h t)
  simp [this]

end Marks

end APFSib.ClosingOnTheOccupant
