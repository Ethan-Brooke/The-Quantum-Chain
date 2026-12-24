/-
name: APFSib_TrialsMadeOfWholeRunsAndDrawingsAndARuleOfTheBookAskedOnceForEach
title: Trials made of whole runs and drawings and a rule of the book asked once for each
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: Act, Rule, Stand, Step, Goes, drawnIn, billOf, through', trial, theTreesRule. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_FamiliesRunsMergedBillsScoresAndTheMatrixOfARunInLinesCrossed
import Definitions.Def_APFSib_EveryLineCrossedOnceAndTheExchangeMadeByTheTwoMovers
import Theorems.Thm_APFSib_Bills_scores_and_matrices_read_off_settled_forms_after_lines_are_crossed_are_the_ones_the_tree_has
import Theorems.Thm_APFSib_A_hold_of_the_data_brings_the_reference_back_turned_by_one_number_of_knocks_and_asking_that_the_number_be_nought_loses_nothing_and_is_needed

set_option autoImplicit false

namespace APFSib.Lines

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings

open APFSib.HeldRingWorld hiding D lift

open APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.DrawnOccupant

variable {n : ℕ} {eps : ℝ}

/-- an act: one whole run, or the drawing of one output -/
inductive Act (n : ℕ)
  | cross (u : DataRun n)
  | draw (o : Rd n)

/-- a rule of the book, applied once to each act -/
structure Rule (n : ℕ) where
  may : Finset (Rd n) → DataRun n → Outs n → Prop
  left : Finset (Rd n) → DataRun n → Outs n → Finset (Rd n)
  drew : Finset (Rd n) → Rd n → Outs n → Finset (Rd n)
  free : ∀ u o, may ∅ u o
  none : ∀ u o, left ∅ u o = ∅

/-- a form, and what is on the book -/
abbrev Stand (n : ℕ) : Type := Settled' n × Finset (Rd n)

/-- one act: a whole run where the rule lets it be done, or the drawing of an output that stands marked -/
def Step (ρ : Rule n) : Act n → Stand n → Stand n → Prop
  | .cross u, s, t => ρ.may s.2 u (data s.1) ∧ t = (crossed u.lines s.1, ρ.left s.2 u (data s.1))
  | .draw o, s, t => data s.1 o = true ∧ t = (s.1, ρ.drew s.2 o (data s.1))

/-- a trial goes from one stand to another, act by act -/
def Goes (ρ : Rule n) : List (Act n) → Stand n → Stand n → Prop
  | [], s, t => t = s
  | a :: w, s, t => ∃ r, Step ρ a s r ∧ Goes ρ w r t

/-- the outputs drawn anywhere in a trial, each once -/
def drawnIn : List (Act n) → Finset (Rd n)
  | [] => ∅
  | .cross _ :: w => drawnIn w
  | .draw o :: w => insert o (drawnIn w)

/-- the bill of a trial -/
def billOf (eps : ℝ) (w : List (Act n)) : ℝ := eps * (drawnIn w).card

/-- where whole runs, one after another, bring a form -/
def through' (us : List (DataRun n)) (x : Settled' n) : Settled' n := us.foldl (fun x u => crossed u.lines x) x

/-- **the trial:** do the runs, and draw what stands marked at the end -/
noncomputable def trial (us : List (DataRun n)) (x : Settled' n) : List (Act n) := us.map .cross ++ (marks (through' us x)).toList.map .draw

/-- **the tree's own rule, on whole runs:** a run may be done where it changes no reading on the book, and nothing leaves the book -/
def theTreesRule (n : ℕ) : Rule n where
  may K u o := ∀ i ∈ K, data (crossed u.lines (restOf o)) i = o i
  left K _ _ := K
  drew K i _ := insert i K
  free _ _ := fun i hi => absurd hi (Finset.notMem_empty i)
  none _ _ := rfl

end APFSib.Lines
