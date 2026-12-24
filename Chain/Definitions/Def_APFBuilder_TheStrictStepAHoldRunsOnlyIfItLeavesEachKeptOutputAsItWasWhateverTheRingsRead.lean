/-
name: APFBuilder_TheStrictStepAHoldRunsOnlyIfItLeavesEachKeptOutputAsItWasWhateverTheRingsRead
title: The strict step: a hold runs only if it leaves each kept output as it was whatever the rings read
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, the strict step of record 271 beside the older one (Closet builder/674), 23 December 2026. Research, carried under record 196. What fails by it is Sib's of that day, said on the new name. Definitions are placed apart from theorems.
status: definitions only.
statement: in words.
 Defined here: strict, stepS, CtS, three. The strict rule, the strict step, what can follow by it, and three of the four outputs of two rings.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFBuilder_K2_to_K5_and_the_closing_theorem_are_proved_on_the_rebuilt_occupant_with_the_rule_for_what_follows_a_kept_record_left_open_and_the_five_on_the_tree_are_had_from_them
import Theorems.Thm_APFVoid_a_knock_before_a_delivery_is_the_same_knock_after_it_on_the_rings_where_it_has_come_and_both_ends_read_alike
import Definitions.Def_APFVoid_TwoHeldRingsADrawAndATurnBack
import Definitions.Def_APFVoid_TheCheckOfTheBookAtEveryCutOfTheUnknockedRun
import Definitions.Def_APFAuditor_TwoAnswersWrittenOnTwoRingsAndTheWordThatReadsAPairOfThem

set_option autoImplicit false

namespace APFBuilder.StrictStep

open APFPaper1.Continuation APFPaper1.Source APFB06 APFSib.MobiusOccupant.ContextHoldReach APFBuilder.K1OnHeldRings APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFSib.K1OnRecords APFSib.K1OnNRings APFBuilder.AnyRule

/-- **A mark that stays drawn, as the author means it** (record 271): a hold may run only if it leaves each kept output as it was, whatever the rings read.
Nothing leaves the book, and a reading that is drawn goes on it. -/
@[reducible] def strict : AfterARecord where
  runs K h _ := ∀ o ∈ K, ∀ q : Outs _, readAgainst (h.act q) o = readAgainst q o
  left K _ _ := K
  drew K o _ := insert o K
  free _ _ := fun o ho => absurd ho (Finset.notMem_empty o)
  none _ _ := rfl

/-- **The strict step.** It stands beside `stepM`, the older one, where a hold runs if the kept readings come out the same this once. -/
def stepS (m : Made) : (g h : ℕ) → Fr g h → StM m g → StM m h → Prop
  | _, _, Fr.hold h, x, y => y = (m.act _ h x.1, x.2) ∧ ∀ o ∈ x.2, ∀ q : Outs _, readAgainst (h.act q) o = readAgainst q o
  | _, _, Fr.draw o, x, y => y = (x.1, insert o x.2) ∧ readAgainst (m.outs _ x.1) o = true

/-- What can follow, by the strict step. -/
abbrev CtS (m : Made) (e : NNReal) (C : ℕ → NNReal) (g : ℕ) := Cont (stepS m) resource (calibration e) C g

/-- Three of the four outputs of two rings. -/
def three : Finset (Rd 2) := {(0, false), (1, false), (1, true)}

end APFBuilder.StrictStep
