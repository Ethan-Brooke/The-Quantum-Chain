/-
name: APFSib_AHistoryOfRunsAndDrawingsWithItsBookAndItsBillAndTheSharesOfWholeBills
title: A history of runs and drawings with its book and its bill and the shares of whole bills
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: Act, Stand, go, May, Goes, reach, marked, billed, drawing, close, runsOf, openOnes, goingOn, wholeScore, wholeOwn, wholeShare. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatIsStillInHoldOnceSomeOutputsOfAContextAreRecorded
import Theorems.Thm_APFSib_What_is_left_is_in_the_class_after_every_set_of_records_exactly_when_every_hold_there_is_is_one_of_the_contexts_own

set_option autoImplicit false

namespace APFSib.ItsOwnStates

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open APFSib.ClosingOnTheOccupant hiding share Question Asked Change paid sound fragment changes the_bills_say the_share_is_a_trace every_channel_is_approached every_measurement_is_approached every_change_is_a_channel the_far_end_as_ruled the_two_members_compose shares_of_each_multiply

open APFSib.EveryContext APFSib.AnyContext

open APFSib.DrawnOccupant (DataRun Settled' data testsOf they_test MarksAll settled_by_the_readings)

open APFSib.StandsFor (Own nothing words one_matrix own_of own_family words_there nothing_num sum_times one_effect effect_herm rests_goes_with_effects)

open scoped ComplexOrder

variable {n k : ℕ} {F : Context n} {K : Finset (Rd n)}

variable (F) in
/-- one act of a history: a whole run of the context's own, or the drawing of one output -/
inductive Act where
  | run (u : Own F)
  | draw (o : Rd n)

variable (F) in
/-- a state, and what is recorded -/
abbrev Stand : Type := F.X × Finset (Rd n)

/-- what an act does. A run writes nothing. A drawing records its output if it stands marked, and otherwise is no drawing -/
def go : Act F → Stand F → Stand F
  | .run u, s => (F.run u.steps s.1, s.2)
  | .draw o, s => (s.1, if F.reads s.1 o = true then insert o s.2 else s.2)

/-- the strict rule: a run may be done only if it leaves every record that stands as it was, on every state -/
def May : Act F → Stand F → Prop
  | .run u, s => Leaves u s.2
  | .draw _, _ => True

def Goes : List (Act F) → Stand F → Prop
  | [], _ => True
  | a :: h, s => May a s ∧ Goes h (go a s)

/-- where a history comes to -/
def reach (h : List (Act F)) (s : Stand F) : Stand F := h.foldl (fun s a => go a s) s

/-- the outputs that stand marked -/
def marked (x : F.X) : Finset (Rd n) := Finset.univ.filter fun i => F.reads x i = true

/-- **the bill of a whole history** begun with nothing recorded: `eps` for each record, once -/
def billed (eps : ℝ) (h : List (Act F)) (x : F.X) : ℝ := eps * ((reach h (x, ∅)).2.card : ℝ)

/-- draw these outputs, one after another -/
noncomputable def drawing (O : Finset (Rd n)) : List (Act F) := O.toList.map .draw

/-- the test at the close: draw all there is -/
noncomputable def close : List (Act F) := drawing Finset.univ

/-- the runs of a history, with its drawings left out -/
def runsOf : List (Act F) → List (Act F)
  | [] => []
  | .run u :: h => .run u :: runsOf h
  | .draw _ :: h => runsOf h

variable {e : Fin k ≃ {r : Fin n // Open K r}} {x₀ : F.X}

/-- the outputs of the rings with nothing recorded -/
noncomputable def openOnes (K : Finset (Rd n)) : Finset (Rd n) := by classical exact Finset.univ.filter fun i => Open K i.1

/-- **a whole history that goes on after a record:** draw what is recorded, do runs that may still be done, and draw what then stands marked on the rings that are left -/
noncomputable def goingOn (l : List (afterRecords F K e x₀).Step) : List (Act F) := drawing K ++ (l.map (fun s => Act.run s.1) ++ drawing (openOnes K))

/-- the score, and the share, in the bills of whole histories: each begins with nothing recorded, makes the records, goes on, and is tested -/
noncomputable def wholeScore (eps : ℝ) (T : Tests' (afterRecords F K e x₀)) (E : List (Seen (afterRecords F K e x₀))) (S : List (Own (afterRecords F K e x₀))) (P : List (Seen (afterRecords F K e x₀))) : ℝ :=
  (E.flatMap fun a => S.flatMap fun u => P.map fun x => billed eps (goingOn (u.steps ++ (T.test a.reads).steps)) x.1.1 - eps * K.card - eps * k).sum

noncomputable def wholeOwn (eps : ℝ) (T : Tests' (afterRecords F K e x₀)) (S : List (Own (afterRecords F K e x₀))) (P : List (Seen (afterRecords F K e x₀))) : ℝ := wholeScore eps T (after S P) S P

noncomputable def wholeShare (eps : ℝ) (T : Tests' (afterRecords F K e x₀)) (N L : ℕ) (E : List (List (Own (afterRecords F K e x₀)))) (G : List (List (Seen (afterRecords F K e x₀)))) : ℝ :=
  (E.map fun S => (G.map fun P => wholeOwn eps T S P).sum).sum / (N * (G.map fun P => wholeOwn eps T (List.replicate L nothing) P).sum)

end APFSib.ItsOwnStates
