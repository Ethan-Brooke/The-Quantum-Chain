/-
name: APFSEO_OneDrawOfANamedRelativeMarkAndTheStagesOfTwoRuns
title: One draw of a named relative mark and the stages of two runs
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "A reference carried by the raw form" (Closet apf-seo/mobius-raw-rotation-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: offer, admits, stage0, stage1, crossed1, plain2, crossed2, atEnd. The two rings serve each as the other's reference.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TwoRawRingsAndThePhaseOfOneAgainstTheOther
import Theorems.Thm_APFSEO_A_common_quarter_turn_of_two_raw_rings_leaves_their_relative_phase_as_it_is_whatever_holds_follow_and_the_two_channels_are_fixed_by_that_phase_up_to_the_first_rings_own

set_option autoImplicit false

namespace RawRotation

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open RingExperiment MobiusStudy TwoRingStudy Complex

/-- The world at g = 1 has two raw rings. Both participate in the hold.
    The terminal offer asks for one specified relative mark. -/
def offer : List (Hold 2) → Bool → Word Fr 1 1
  | [], b => Word.cons (Fr.draw (0,b)) (Word.nil 1)
  | h :: l, b => Word.cons (Fr.hold h) (offer l b)

/-- A budget of one record is enough for each whole word. -/
def admits (m : Made) (eps : NNReal) (x : StM m 1) (l : List (Hold 2)) (b : Bool) :=
  CtM m eps (fun _ => eps) 1 x ⟨1,offer l b⟩

/-- Initial relative phase is -1. Prepare agreement with two turns. -/
def stage0 : List (Hold 2) := [turn,turn]

def stage1 : List (Hold 2) := [turn,turn,turn]

def crossed1 : List (Hold 2) := [turn,turn,turn,cross]

def plain2 : List (Hold 2) := [turn,turn,turn,turn]

def crossed2 : List (Hold 2) := [turn,turn,turn,cross,turn]

noncomputable def atEnd (m : Made) (l : List (Hold 2)) : Rel :=
  relative (doneTo l (m.outs 1 (seatM m 1).1))

end RawRotation
