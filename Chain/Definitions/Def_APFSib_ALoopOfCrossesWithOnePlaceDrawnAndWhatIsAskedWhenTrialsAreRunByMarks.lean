/-
name: APFSib_ALoopOfCrossesWithOnePlaceDrawnAndWhatIsAskedWhenTrialsAreRunByMarks
title: A loop of crosses with one place drawn, and what is asked when trials are run by marks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, three packets on chance, Closet 81079bedc, 97ebe3d91 and d076520d4, 22 December 2026, on the author's words to him of 16:56, "I do read it that way",
 17:44, "we have that or can prove it - the answer that pays nothing", and 17:55, "derive that answers have chances"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 loop, placeAt: 2b crosses, two to a place, and the place that is drawn. RunByMarks: for each trial, marks that run it, whose how often meets the conditions whole, stays,
 beside and names, and by which an answer to which no run leads never comes. A definition of what is asked, and no claim that a physical trial has it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_MarksThatRunByThemselvesTheirAnswersAndTheModulatorKnockedByALoopOfFiveCrosses
import Definitions.Def_APFSib_HowOftenAnAnswerOfMarksComes
import Theorems.Thm_APFSib_finitely_many_marks_come_round_the_modulator_in_a_loop_of_five_crosses_after_twenty_steps_and_a_completed_runs_bill_over_the_whole_is_how_often_two_readings_are_alike
import Theorems.Thm_APFSib_every_answer_read_off_finitely_many_marks_comes_a_fixed_fraction_of_the_time_and_the_fractions_sum_to_one

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Topology

variable {k j : ℕ} (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

/-- A loop of `2b` crosses, two to a place. One place is drawn, and the drawing goes round. The answer is read off where it is. -/
noncomputable def loop (b : ℕ) (hb : 1 ≤ b) (r : Fin b → Fin k) : Marks k where
  ι := Fin b × Bool
  fin := inferInstance
  dec := inferInstance
  reads i := if i.2 then [(i.1, false)] else [((finRotate b).symm i.1, true)]
  start i := xor (decide (i.1 = ⟨0, hb⟩)) (!i.2)
  answer s := by classical exact if h : ∃ q, s (q, true) = true then r h.choose else r ⟨0, hb⟩

/-- The place that is drawn, after so many turns on. -/
def placeAt (b : ℕ) (hb : 1 ≤ b) (q : ℕ) : Fin b := ⟨q % b, Nat.mod_lt _ hb⟩

/-- **What is asked when trials are run by marks.** `run` gives, for each trial, the marks that run it over and over. That its answers
have a how often is not asked. `whole` is B01: two trials that nothing later tells apart have each answer come as often. `stays`,
`beside` and `names` are as before, said of how often. `noRun`: an answer to which no run leads never comes. -/
structure RunByMarks (run : ∀ k g : ℕ, Prep g → Full eps (T g) k → Marks k) : Prop where
  whole : ∀ k g P P' (M M' : Full eps (T g) k), NothingLaterTells eps (T g) M M' P P' → ∀ o, (run k g P M).howOften o = (run k g P' M').howOften o
  stays : ∀ k j g P (M : Full eps (T g) k) (R : Later eps (T g) k j) o,
    (run k g P M).howOften o = ∑ x, (run (k * j) g P (M.andThen eps heps (T g) (hT g) R)).howOften (finProdFinEquiv (o, x))
  beside : ∀ k g m (P : Prep g) (Q : Prep m) (M : Full eps (T g) k) o, (run k (g * m) (besideIt P Q) (M.alongside eps heps T hT m)).howOften o = (run k g P M).howOften o
  names : ∀ k g P (M : Full eps (T g) k) (s : Equiv.Perm (Fin k)) o, (run k g P (M.named eps (T g) s)).howOften o = (run k g P M).howOften (s o)
  noRun : ∀ k g P (M : Full eps (T g) k) o, M.S o = [] → ∀ t, (run k g P M).comes t ≠ o

end APFSib.ClosingOnTheOccupant
