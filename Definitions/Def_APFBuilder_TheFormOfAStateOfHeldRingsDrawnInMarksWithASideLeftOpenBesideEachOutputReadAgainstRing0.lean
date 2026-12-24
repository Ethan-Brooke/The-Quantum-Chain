/-
name: APFBuilder_TheFormOfAStateOfHeldRingsDrawnInMarksWithASideLeftOpenBesideEachOutputReadAgainstRing0
title: The form of a state of held rings drawn in marks with a side left open beside each output read against ring 0
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, B01 and line C5 of the calculus (Closet builder/665), 23 December 2026. Research, carried under record 196. Definitions are placed apart from theorems.
status: definitions only.
statement: in words.
 Defined here: asDrawn, allOf, turnedBack, readingOf, sideOf, listed, formOf, taking, rawAfter. And what comes next as a taking of sides.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFCalculus_the_calculus_of_the_inputs_in_seven_lines_from_the_Laws_of_Form_definitions_alone_and_no_reading_it_keeps_counts_marks_or_tells_which_was_drawn_first
import Definitions.Def_APFBuilder_WhatMayBeDoneAndWhatIsLeftOnTheBookOnceARecordIsKeptLeftOpenAndTheStepsBySuchARule
import Theorems.Thm_APFBuilder_K2_to_K5_and_the_closing_theorem_are_proved_on_the_rebuilt_occupant_with_the_rule_for_what_follows_a_kept_record_left_open_and_the_five_on_the_tree_are_had_from_them

set_option autoImplicit false

namespace APFBuilder.StatesAsForms

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFBuilder.AnyRule LawsOfForm

variable {n : ℕ}

/-- an output as it is drawn: a mark, or nothing -/
def asDrawn (b : Bool) : Expr := if b then eMarked else .blank

/-- all of these: a mark round their crossings, side by side -/
def allOf (l : List Expr) : Expr := .cross (join (l.map .cross))

/-- a reading of a ring with outputs `x, y` against one with outputs `a, b`: one of four, by where `a, b` stands -/
def turnedBack (a b x y : Expr) : Expr :=
  join [allOf [.cross a, .cross b, x], allOf [a, .cross b, y], allOf [a, b, .cross x], allOf [.cross a, b, .cross y]]

/-- an output of a ring read against ring 0, drawn from the raw outputs of both -/
def readingOf (z : Outs (n + 1)) (o : Rd n) : Expr :=
  let a := asDrawn (z (0, false)); let b := asDrawn (z (0, true))
  let x := asDrawn (z (o.1.succ, false)); let y := asDrawn (z (o.1.succ, true))
  if o.2 then turnedBack a b y (.cross x) else turnedBack a b x y

/-- the side left open beside an output -/
def sideOf (o : Rd n) : ℕ := 2 * o.1 + (if o.2 then 1 else 0)

/-- the outputs of a context, in a list -/
def listed (n : ℕ) : List (Rd n) := (List.finRange n).flatMap fun r => [(r, false), (r, true)]

/-- **The form of a state:** for each output, a side left open beside its reading; marked while nothing is taken that does not read marked -/
def formOf (z : Outs (n + 1)) : Expr := .cross (join ((listed n).map fun o => allOf [.var (sideOf o), .cross (readingOf z o)]))

/-- what comes next takes the sides of the outputs it draws, and leaves the rest -/
def taking (S : Finset (Rd n)) : ℕ → Bool := fun k => decide (∃ o ∈ S, sideOf o = k)

/-- the raw outputs after some holds -/
def rawAfter (l : List (Hold n)) (z : Outs (n + 1)) : Outs (n + 1) := l.foldl (fun z h => (lift h).act z) z

variable [ru : AfterARecord] (m : Made)

variable (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

end APFBuilder.StatesAsForms
