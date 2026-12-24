/-
name: APFAuditor_a_trials_marks_never_show_one_answer_between_two_of_the_other_in_three_steps_and_any_period_of_N_in_a_row_is_divisible_by_the_Nth_power_of_the_denominator
title: A trial's marks never show one answer between two of the other in three steps, and any period of N in a row is divisible by the Nth power of the denominator
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 295, controls on Sib's page on the scatter, Closet f92c8ba29, auditor/295/check294, 22 December 2026; research, carried under record 196. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. three: with two answers that both come some of the time, the marks of one trial's account never show 0, 1, 0 in three steps in a row, while the marks of three such trials in a row
    give that string some of the time.
 2. period: if an answer comes u times in v, in lowest terms, every period of the marks of N such trials in a row is divisible by v^N.
note: 1 is of the steps of the marks, and not of completed launches. 2 is a bound on the states of a closed finite machine. No bill for each bit is assumed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_with_every_record_kept_trials_in_a_row_are_one_trial_by_whose_account_the_strings_come_as_products_and_the_count_scatters_as_in_independent_trials
import Theorems.Thm_APFSib_two_members_asked_side_by_side_answer_in_the_one_share_times_the_other_and_marks_that_go_through_a_trials_own_account_give_each_answer_its_share
import Theorems.Thm_APFAuditor_an_answer_whose_drawn_and_undrawn_are_equal_never_comes_exactly_when_what_it_is_owed_at_the_start_covers_the_greatest_tally_of_one_time_through
import Definitions.Def_APFSib_MembersAskedSideBySideTheSecondAskedAfterTheFirstAndManyAskedAtOnceOrInARow
import Definitions.Def_APFSib_MarksThatGoThroughATrialsAccountManyMembersPreparedAlikeAndTheStringThatAnAnswerSays

set_option autoImplicit false

namespace APFAuditor.Block295

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

open APFSib.ClosingOnTheOccupant

open scoped Topology

variable {k j : ℕ} (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

include heps hT in
theorem three {n : ℕ} (P : Prep n) (M : Full eps (T n) 2) (m : Marks 2)
    (h : ByItsAccount eps T P M m) (pos : ∀ o, m.howOften o ≠ 0)
    (b : Marks (rings 2 3))
    (hb : ByItsAccount eps T (many P 3) (M.inARow eps heps T hT 3) b) :
    (∀ t, [m.comes t, m.comes (t+1), m.comes (t+2)] ≠ [0,1,0]) ∧
    ∃ z, said 3 z = [0,1,0] ∧ b.howOften z ≠ 0 := by
  constructor
  · obtain ⟨A,hA,d,_,rfl⟩ := h
    intro t
    have v := APFAuditor.X294.duplicate A hA d t
    intro eq
    injection eq with x tail
    injection tail with y tail2
    injection tail2 with z
    dsimp only at v
    rw [x,y,z] at v
    norm_num at v
  · obtain ⟨z,hz,_⟩ := (every_string (k := 2) 3).2 [0,1,0] rfl
    refine ⟨z,hz,?_⟩
    rw [(the_scatter eps heps T hT P M m h 3 _ (Or.inr rfl) b hb 0).1 z,hz]
    simp [pos]

include heps hT in
theorem period {n : ℕ} (P : Prep n) (M : Full eps (T n) k) (m : Marks k)
    (h : ByItsAccount eps T P M m) (N : ℕ) (o : Fin k) (u v : ℕ)
    (hv : 0 < v) (co : Nat.Coprime u v) (freq : m.howOften o = (u : ℝ)/v)
    (b : Marks (rings k N))
    (hb : ByItsAccount eps T (many P N) (M.inARow eps heps T hT N) b)
    (a p : ℕ) (hp : 1 ≤ p) (round : ∀ t, a ≤ t → b.comes (t+p) = b.comes t) :
    v ^ N ∣ p := by
  obtain ⟨z,hz,_⟩ := (every_string (k := k) N).2 (List.replicate N o) (by simp)
  have r := (the_scatter eps heps T hT P M m h N _ (Or.inr rfl) b hb o).1 z
  rw [hz,List.map_replicate,List.prod_replicate,freq,div_pow,b.howOften_eq a p hp round] at r
  have e := (div_eq_div_iff (by positivity) (by positivity)).mp r
  have t : (comings b.comes z (a+p) - comings b.comes z a) * v^N = u^N * p := by exact_mod_cast e
  exact (co.symm.pow N N).dvd_of_dvd_mul_left ⟨_,t.symm.trans (Nat.mul_comm _ _)⟩

end APFAuditor.Block295
