/-
name: APFSib_FiveLinesOnHowOftenAnAnswerComesFourOfOneTrialAndOneThatSetsTwoTrialsSideBySide
title: Five lines on how often an answer comes, four of one trial and one that sets two trials side by side
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the final pieces, Closet 81a62968e, 22 December 2026, on the author's word to him of 20:09, "Derive the final pieces"; research, carried under record 196.
 Definitions are placed apart from theorems. One bound letter is renamed, as the gate asks. No statement is changed.
status: definitions only.
statement: in words.
 ReadInTheTrial: net, names, noRun, one. AsTheInputsSay: these and stays. BesideIsIdle: a member held beside and not asked changes nothing. RunAsTheInputsSay: the lines said of marks
 that run each trial. Definitions of what is asked, and no claim that anything has it. That the sentences quoted say so of a how often is Sib's reading. Later.alongside: a later asking
 with a further member held beside.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_RoundTripsOutByOneRunAndHomeByAnother
import Theorems.Thm_APFSib_beside_a_second_member_a_next_question_has_answers_of_equal_share_that_leave_one_thing_as_many_under_each_answer_as_its_share_and_odd_strings_are_rare

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Topology

variable {k j n : ℕ} (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

/-- **What the installed sentences say of a how often.** `H k g P M o` is how often answer `o` comes when `P` is prepared and `M` is asked, every record kept.
`net`, the basement: "A record of a family that keeps no record of its members reads the family's ways ... only through their oriented multiplicity". So if the
ways of each answer come to the same in two askings of one preparation, each answer comes as often in both.
`names`, B06: "each distinction has one record, the same in every protocol". So a new name for an answer does not change it.
`noRun`, B06: "a protocol draws the distinction exactly when it keeps that record". So an answer that no run leads to does not come.
`one`: at each trial one answer comes. -/
structure ReadInTheTrial (H : ∀ k g : ℕ, Prep g → Full eps (T g) k → Fin k → ℝ) : Prop where
  net : ∀ k g P (M M' : Full eps (T g) k), (∀ o, does M.L (M.S o) *ᵥ famNum P.1 = does M'.L (M'.S o) *ᵥ famNum P.1) → H k g P M = H k g P M'
  names : ∀ k g P (M : Full eps (T g) k) (s : Equiv.Perm (Fin k)) o, H k g P (M.named eps (T g) s) o = H k g P M (s o)
  noRun : ∀ k g P (M : Full eps (T g) k) o, M.S o = [] → H k g P M o = 0
  one : ∀ k g P (M : Full eps (T g) k), ∑ o, H k g P M o = 1

/-- And one that sets two trials side by side, one with a later asking and one without.
`stays`, the basement: "A kept record is a mark that stays drawn." So an answer comes as often where nothing more is asked as it comes, with some later answer after
it, where more is asked: what is asked later does not reach back. -/
structure AsTheInputsSay (H : ∀ k g : ℕ, Prep g → Full eps (T g) k → Fin k → ℝ) : Prop extends ReadInTheTrial eps T H where
  stays : ∀ k j g P (M : Full eps (T g) k) (R : Later eps (T g) k j) o, H k g P M o = ∑ x, H (k * j) g P (M.andThen eps heps (T g) (hT g) R) (finProdFinEquiv (o, x))

/-- One thing more, for a trial with no room beside it: another member, held beside and not asked, does not change how often an answer comes. -/
def BesideIsIdle (H : ∀ k g : ℕ, Prep g → Full eps (T g) k → Fin k → ℝ) : Prop :=
  ∀ k g m (P : Prep g) (Q : Prep m) (M : Full eps (T g) k), H k (g * m) (besideIt P Q) (M.alongside eps heps T hT m) = H k g P M

variable {H : ∀ k g : ℕ, Prep g → Full eps (T g) k → Fin k → ℝ}

/-- What is asked next of the first two, while a third is held beside. -/
def Later.alongside (m : ℕ) {g : ℕ} (R : Later eps (T g) k j) : Later eps (T (g * m)) k j where
  L := R.L * 1
  S o x := branchOfBoth (R.S o x) [[]]
  hL := Nat.mul_pos R.hL one_pos
  all o := by
    rw [all_iff eps heps (T (g * m)) (hT _) _ (Nat.mul_pos R.hL one_pos)]
    have h := (all_iff eps heps (T g) (hT g) R.L R.hL (R.S o)).1 (R.all o)
    have e : does 1 ([[]] : Branch m) = 1 := by simp [does, runNum, ract]
    simp only [does_both, e, both_adj, both_mul, conjTranspose_one, one_mul]
    simp only [both, map_one, mul_one, ← map_sum, h]

/-- The same, asked of marks. A trial is run by finitely many marks: "Beneath the commitments is the calculus of the mark". `one` is not asked, for of marks
it is a theorem (43), and so is that there is a how often at all. -/
structure RunAsTheInputsSay (run : ∀ k g : ℕ, Prep g → Full eps (T g) k → Marks k) : Prop where
  net : ∀ k g P (M M' : Full eps (T g) k), (∀ o, does M.L (M.S o) *ᵥ famNum P.1 = does M'.L (M'.S o) *ᵥ famNum P.1) → ∀ o, (run k g P M).howOften o = (run k g P M').howOften o
  stays : ∀ k j g P (M : Full eps (T g) k) (R : Later eps (T g) k j) o,
    (run k g P M).howOften o = ∑ x, (run (k * j) g P (M.andThen eps heps (T g) (hT g) R)).howOften (finProdFinEquiv (o, x))
  names : ∀ k g P (M : Full eps (T g) k) (s : Equiv.Perm (Fin k)) o, (run k g P (M.named eps (T g) s)).howOften o = (run k g P M).howOften (s o)
  noRun : ∀ k g P (M : Full eps (T g) k) o, M.S o = [] → ∀ t, (run k g P M).comes t ≠ o

end APFSib.ClosingOnTheOccupant
