/-
name: APFAuditor_under_the_four_lines_of_one_trial_the_trace_rule_for_an_answer_says_the_same_as_one_comparison_with_one_later_asking
title: Under the four lines of one trial, the trace rule for an answer says the same as one comparison with one later asking
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 296, on Sib 665 and builder 631 and 632, Closet 80f74fdf8, auditor/296/check294, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. oneComparison: for each preparation and asking there is one later asking, the same for every rule, so that under the four lines an answer comes as often with it as without it exactly when it comes by the trace rule.
 2. fourthFailsHere: the fourth power keeps the four lines and leaves an idle member idle, and fails such a comparison on two rings.
 3. originalLimit: marks that run each trial as the five lines say give each answer the trace rule in the long run.
note: So this one comparison is what a physical construction would have to give. To assert it is to assert the number. That a number says how often an answer comes is a reading, and is not ruled. No probability rule is derived from the inputs. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFAuditor_by_the_four_lines_of_one_trial_alone_one_later_asking_fixed_beforehand_gives_every_first_answer_its_share_when_its_later_answers_are_summed
import Theorems.Thm_APFSib_over_launches_an_answer_written_in_the_rings_of_a_second_member_is_read_again_after_whatever_is_asked_and_answers_so_told_apart_still_come_alike
import Theorems.Thm_APFSib_the_fourth_power_keeps_the_four_lines_of_one_trial_and_is_not_the_trace_rule_so_the_line_on_later_askings_shuts_it_out
import Definitions.Def_APFSib_AnAnswerWrittenByAnExchangeOfRingsAndTheRingsExchangedBack
import Definitions.Def_APFSib_TheFourthPowerMadeToSumToOne

set_option autoImplicit false

namespace APFAuditor.Fixed296

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

open APFSib.ClosingOnTheOccupant

open scoped Topology

variable {k j n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

include heps hT in
/-- The counterlaw even respects arbitrary idle neighbors. On one two-answer
question the dropped line fails at the same width, on the constructed refinement. -/
theorem fourthFailsHere :
    ReadInTheTrial eps T (fourth eps T) ∧ BesideIsIdle eps heps T hT (fourth eps T) ∧
    ∃ (P : Prep 2) (M : Full eps (T 2) 2) (o : Fin 2) (j : ℕ) (R : Later eps (T 2) 2 j),
      fourth eps T 2 2 P M o ≠ ∑ x, fourth eps T (2*j) 2 P
        (M.andThen eps heps (T 2) (hT 2) R) (finProdFinEquiv (o,x)) := by
  obtain ⟨h,P,M,o,ne⟩ := only_the_staying_shuts_out_the_fourth_power eps heps T hT
  obtain ⟨j,R,s⟩ := refineHere eps heps T hT P M
  refine ⟨h,?_,P,M,o,j,R,fun eq => ne (eq.trans (s _ h o))⟩
  intro k g m p q A
  have w := (one_and_only_one eps heps T hT fun _ g P M => M.of eps (T g) P).2 fun _ _ _ _ _ => rfl
  have t := w.2 k g m p q A
  funext z
  simp only [fourth,t]

include heps hT in
/-- At any original width and on a fixed instrument, only this marginal is
needed. Matching counts on the paired streams would suffice. -/
theorem oneComparison (P : Prep n) (M : Full eps (T n) k) :
    ∃ (j : ℕ) (R : Later eps (T n) k j), ∀ H, ReadInTheTrial eps T H →
    ∀ o, (H k n P M o = ∑ x, H (k*j) n P (M.andThen eps heps (T n) (hT n) R)
      (finProdFinEquiv (o,x))) ↔ H k n P M o = (rho (alone P).1 * backOf 1 M.L [M.S o]).trace.re := by
  obtain ⟨j,R,s⟩ := refineHere eps heps T hT P M
  refine ⟨j,R,fun H h o => ?_⟩
  rw [s H h o, ← (the_share_is_a_trace eps heps (T n) (hT n) 1 M.L le_rfl M.hL _ (alone P)).1]
  rfl

include heps hT in
theorem originalLimit (run : ∀ k g : ℕ, Prep g → Full eps (T g) k → Marks k)
    (h : RunAsTheInputsSay eps heps T hT run) (P : Prep n) (M : Full eps (T n) k) (o : Fin k) :
    Filter.Tendsto (fun N : ℕ => (comings (run k n P M).comes o N : ℝ) / N)
      Filter.atTop (𝓝 (rho (alone P).1 * backOf 1 M.L [M.S o]).trace.re) := by
  have c : AsTheInputsSay eps heps T hT fun k g P M o => (run k g P M).howOften o :=
    ⟨⟨fun k g P M M' t => funext (h.net k g P M M' t), h.names,
      fun k g P M o e => (run k g P M).howOften_never o (h.noRun k g P M o e), fun k g P M => (run k g P M).every_answer_has_a_how_often.2.2.1⟩, h.stays⟩
  have z := noExtraRoom eps heps T hT c P M o
  rw [← (the_share_is_a_trace eps heps (T n) (hT n) 1 M.L le_rfl M.hL _ (alone P)).1]
  change Filter.Tendsto _ _ (𝓝 (M.of eps (T n) P o))
  rw [← z]
  exact (run k n P M).every_answer_has_a_how_often.1 o

end APFAuditor.Fixed296
