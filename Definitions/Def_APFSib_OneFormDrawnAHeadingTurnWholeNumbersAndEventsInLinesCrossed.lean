/-
name: APFSib_OneFormDrawnAHeadingTurnWholeNumbersAndEventsInLinesCrossed
title: One form drawn a heading turn whole numbers and events in lines crossed
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: left, OneFormed, place, IsHeadingTurn, phZ, numberZ, wholes, sides, onSides, RunEf, RunMs, runFragment, toOld, runsAct. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_StatesQuestionsMeasurementsAndChangesMadeOfCrossings
import Definitions.Def_APFSib_TheFragmentMadeOfTheDrawnFormAndItsTwoMembersTogether
import Definitions.Def_APFSib_WhatTheClosingTheoremSaysOfTheDrawnFormInLinesCrossed
import Theorems.Thm_APFSib_Every_state_and_every_measurement_of_the_drawn_form_is_had_from_families_and_events_of_crossings_and_two_states_kept_apart_go_together
import Theorems.Thm_APFSib_The_drawn_form_gives_a_sound_form_where_every_change_is_had_and_every_channel_is_approached_and_the_two_members_compose
import Theorems.Thm_APFSib_The_closing_theorem_holds_in_lines_crossed_and_its_six_items_hold_together_on_one_choice_of_tests

set_option autoImplicit false

namespace APFSib.Lines

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K5OnTheOccupant APFSib.DrawnOccupant APFMark.Inside APFBuilder.FamiliesAsForms APFBuilder.Derived662 APFBuilder.Derived661

open scoped ComplexOrder

variable {n : ℕ} {eps : ℝ} {T : Outs n → DataRun n}

/-- what a family leaves drawn when it is prepared by the runs `A`, asked by the runs `S` beside `L` times nothing, and tested by itself -/
def left (T : Outs n → DataRun n) (A S : List (DataRun n)) (L : ℕ) (P : Fam n) : List (Outs n) :=
  (after A P).flatMap fun e => (List.replicate L (nothing : DataRun n) ++ S).flatMap fun u : DataRun n => (after A P).map fun x => data (crossed (T (data e)).lines (crossed u.lines x))

/-- **two families are one form,** for every question that may be asked: what they leave drawn, the one with the other turned over, is its own reverse in the calculus -/
def OneFormed (T : Outs n → DataRun n) (P P' : Fam n) : Prop :=
  ∀ (A S : List (DataRun n)) (L : ℕ), 1 ≤ L ∧ S.length ≤ L → ItsOwnReverse (oneWithTheOtherTurnedOver (left T A S L P) (left T A S L P'))

variable {d : ℕ}

/-- the place a run of hops reaches: forms at rest that read the marks it leaves, and all that is one form with them -/
def place (T : Outs (d + 1) → DataRun (d + 1)) (w : List (Fin d × Bool)) : Quot (OneFormed T) := Quot.mk _ ((marksOf w).map restOf)

/-- **a heading turn** of rings `j` and `k`, by what is read: after it `j` reads what `k` read with both outputs turned over, `k` reads what `j` read, and the rest read as before -/
def IsHeadingTurn (j k : Fin n) (h : DataRun n) : Prop :=
  ∀ (x : Settled' n) (b : Bool), data (crossed h.lines x) (j, b) = !data x (k, b) ∧ data (crossed h.lines x) (k, b) = data x (j, b) ∧ ∀ r, r ≠ j → r ≠ k → data (crossed h.lines x) (r, b) = data x (r, b)

/-- the whole Gaussian number that a pair of outputs reads -/
def phZ : Bool → Bool → GaussianInt
  | false, false => 1
  | true, false => ⟨0, 1⟩
  | true, true => -1
  | false, true => ⟨0, -1⟩

/-- a family's reading at ring `a`, as a whole Gaussian number -/
def numberZ (P : Fam n) (a : Fin n) : GaussianInt := (P.map fun x => phZ (data x (a, false)) (data x (a, true))).sum

/-- **what a run does, in whole Gaussian numbers:** its column at `r` is read off the two forms of `alone r` -/
def wholes (u : DataRun n) : Matrix (Fin n) (Fin n) GaussianInt := of fun a r => ⟨-((numberZ (after [u] (alone r)) a).re / 2), -((numberZ (after [u] (alone r)) a).im / 2)⟩

/-- the raw form's two sides at each ring, off a family: how often each output of the ring stands marked, less how often not -/
def sides (P : Fam n) : Fin n → ℤ × ℤ := fun r => (count P (r, false), count P (r, true))

/-- what a run does to any two sides -/
def onSides (u : DataRun n) (x : Fin n → ℤ × ℤ) : Fin n → ℤ × ℤ := fun r => (((wholes u *ᵥ gaussN x) r).re, ((wholes u *ᵥ gaussN x) r).im)

/-- the effects that runs generate: made of what runs do, self-adjoint, and read from nought to one -/
abbrev RunEf (n : ℕ) : Type := {E : Matrix (Fin n) (Fin n) ℂ // E ∈ Algebra.adjoin ℝ (Set.range (does (n := n))) ∧ Eᴴ = E ∧ ∀ y : Fin n → ℂ, 0 ≤ twoEnded y y E ∧ twoEnded y y E ≤ twoEnded y y 1}

abbrev RunMs (n : ℕ) : Type := Σ k : ℕ, {E : Fin k → RunEf n // ∑ i, (E i).1 = 1}

/-- the older far end's fragment, with its effects made of what runs do: states are numbers of size one -/
noncomputable def runFragment (n : ℕ) : APFTarget.Fragment where
  St := {x : Fin n → ℂ // twoEnded x x 1 = 1}
  Ef := RunEf n
  Ms := RunMs n
  Out m := Fin m.1
  outFin _ := inferInstance
  effectOf m o := m.2.1 o
  weight s x := twoEnded s.1 s.1 x.1

/-- an effect of either fragment is one of the other's -/
def toOld (x : RunEf n) : APFSib.TheFarEndAtTheEnds.OccEf n := ⟨x.1, by rw [the_ring_words_generate_every_complex_map]; exact Algebra.mem_top, x.2.2⟩

/-- its processes: runs of crossings, each acting on a state's number by its matrix -/
noncomputable def runsAct (n : ℕ) : APFTarget.Processes (runFragment n) where
  Pr := DataRun n
  act u s := ⟨does u *ᵥ s.1, by rw [does_eq]; exact ((APFSib.TheFarEndAtTheEnds.occupantProcesses n).act u.word s).2⟩

end APFSib.Lines
