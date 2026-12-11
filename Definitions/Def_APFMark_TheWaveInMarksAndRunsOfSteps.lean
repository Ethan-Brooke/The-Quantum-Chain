/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-25; not gated, not reviewed)
name: APFMark_TheWaveInMarksAndRunsOfSteps
title: A run of steps on an arrangement of marks, a run whose every step changes the value, and the world of the wave in marks
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's direction of 2026-11-25, 20:19 Pacific time ("Proceed"), given on this seat's plan
 for returning to the wave (note of pass 191, section 5). The second note of session EthanBrooke-01WrrBvt
 of 2026-11-25, whose statement F is about such a run. Def_APFMark_MarksDrawnAndArrangementsWithAHole.
 FOUNDATION_INPUTS is not consumed.
standing: two definitions, and a world (four definitions). The world is supplied; it is not a world of the
 inputs. THAT A MARK DRAWN IS A RECORD KEPT BY THE PROCESS THAT DREW IT IS NOT RULED; the world says
 "draws a mark" and leaves "keeps a record" to the reader.
statement: definitions only, and no claim.
contents: runOf: the arrangement left when the steps of a list, each an arrangement with a hole, are
 taken one after another. EveryStepChangesTheValue: each step of the run changes the value of what it is
 given. MarkWave: the state is an arrangement as drawn and the side is its value; the one perturbation
 crosses the whole arrangement; the first protocol lets that stand and the second crosses again; the
 second draws a mark and the first draws none; twice is two crossings.
-/
import Definitions.Def_APFMark_MarksDrawnAndArrangementsWithAHole
import Mathlib.Data.Set.Basic

set_option autoImplicit false
namespace APFMark

open LawsOfForm

/-- The arrangement left when the steps of a list are taken one after another. -/
def runOf : Form → List Hole → Form
  | a, [] => a
  | a, c :: cs => runOf (fill c a) cs

/-- Each step of the run changes the value of what it is given. -/
def EveryStepChangesTheValue : Form → List Hole → Prop
  | _, [] => True
  | a, c :: cs => value (fill c a) ≠ value a ∧ EveryStepChangesTheValue (fill c a) cs

namespace MarkWave

/-- One perturbation: a crossing of the whole arrangement. -/
def pert : Set (Form → Form) := {t | t = Form.cross}

/-- Two protocols. The first lets the perturbation stand. The second crosses again. -/
def after (q : Bool) (t : Form → Form) (x : Form) : Form := if q then Form.cross (t x) else t x

/-- The second protocol draws a mark; the first draws none. -/
def drawsAMark (q : Bool) : Prop := q = true

/-- Two crossings. -/
def twice (x : Form) : Form := Form.cross (Form.cross x)

end MarkWave
end APFMark
