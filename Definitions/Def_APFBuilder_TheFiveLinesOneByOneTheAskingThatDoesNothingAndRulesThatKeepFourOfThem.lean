/-
name: APFBuilder_TheFiveLinesOneByOneTheAskingThatDoesNothingAndRulesThatKeepFourOfThem
title: The five lines one by one, the asking that does nothing, and rules that keep four of them
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 22 December 2026, on Sib 665 (20:25), section 2, item 3, which asks for a sentence on a member held beside and not asked; research, under record 196.
status: definitions only.
statement: in words.
 idle: the later asking that does nothing and has one answer. Line: the five lines, one by one. blind, firstOnTheList, halfByName: three rules for how often an answer comes, each made to
 break one line.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheFourthPowerMadeToSumToOne
import Theorems.Thm_APFBuilder_the_five_lines_give_every_answer_of_every_trial_its_share_on_the_same_rings_with_no_member_held_beside_and_nothing_else_meets_them
import Theorems.Thm_APFSib_the_fourth_power_keeps_the_four_lines_of_one_trial_and_is_not_the_trace_rule_so_the_line_on_later_askings_shuts_it_out

set_option autoImplicit false

namespace APFBuilder.InPlace

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant APFSib.ClosingOnTheOccupant

open scoped ComplexOrder Topology

variable {k j : ℕ} (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

variable {H : ∀ k g : ℕ, Prep g → Full eps (T g) k → Fin k → ℝ}

/-- The asking that does nothing, and has one answer. -/
def idle (g : ℕ) : Later eps (T g) k 1 where
  L := 1
  S _ _ := [[]]
  hL := le_rfl
  all _ := by
    rw [all_iff eps heps (T g) (hT g) _ le_rfl, Fin.sum_univ_one]
    simp [does, runNum, ract]

/-- The five lines, one by one. -/
def Line (H : ∀ k g : ℕ, Prep g → Full eps (T g) k → Fin k → ℝ) : Fin 5 → Prop := ![
  ∀ k g P (M M' : Full eps (T g) k), (∀ o, does M.L (M.S o) *ᵥ famNum P.1 = does M'.L (M'.S o) *ᵥ famNum P.1) → H k g P M = H k g P M',
  ∀ k g P (M : Full eps (T g) k) (s : Equiv.Perm (Fin k)) o, H k g P (M.named eps (T g) s) o = H k g P M (s o),
  ∀ k g P (M : Full eps (T g) k) o, M.S o = [] → H k g P M o = 0,
  ∀ k g P (M : Full eps (T g) k), ∑ o, H k g P M o = 1,
  ∀ k j g P (M : Full eps (T g) k) (R : Later eps (T g) k j) o, H k g P M o = ∑ x, H (k * j) g P (M.andThen eps heps (T g) (hT g) R) (finProdFinEquiv (o, x))]

/-- The apparatus that does not look at what was prepared, and answers as for rings that read alike. -/
noncomputable def blind (k g : ℕ) (P : Prep g) (M : Full eps (T g) k) (o : Fin k) : ℝ := if h : 1 ≤ g then M.of eps (T g) (ones g h) o else M.of eps (T g) P o

open Classical in
/-- The first answer on the list that has any share always comes. -/
noncomputable def firstOnTheList (k g : ℕ) (P : Prep g) (M : Full eps (T g) k) (o : Fin k) : ℝ := if M.of eps (T g) P o ≠ 0 ∧ ∀ o' < o, M.of eps (T g) P o' = 0 then 1 else 0

/-- Half by the shares, and half alike for every name on the list. -/
noncomputable def halfByName (k g : ℕ) (P : Prep g) (M : Full eps (T g) k) (o : Fin k) : ℝ := (M.of eps (T g) P o + 1 / k) / 2

end APFBuilder.InPlace
