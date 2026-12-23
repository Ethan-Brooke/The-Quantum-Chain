/-
name: APFVoid_AQuestionAcrossTheTwoRingsAndTheWireThatAsksIt
title: A question across the two rings, and the wire that asks it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 contact: whether two marks of the one each differ from one of the other. mismatch, panel, test: the wire and the question.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheRawAnswerOfOneCellAtTheThreeStops
import Theorems.Thm_APFVoid_with_four_headings_and_the_first_two_stops_given_keeping_one_raw_answer_through_the_three_stops_is_the_shared_turn

set_option autoImplicit false

namespace Astra.JointContact316

open LawsOfForm APFOne APFPaper1.Continuation APFSib.JointSheets

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132 Seeker.Sheet222

open Seeker.Meet317 (Local Lead wireAt runAt see)

open Astra.CommonRead316 Astra.DutyTrace316 Astra.KnockAfterKeeper316

open Astra.ExchangeMates316.Families (product)

open Astra.DutyReaders316 (answers)

open Astra.NumericalInteractions316 (turn)

def contact (a : Setting) : Bool := (a.1.1 != a.2.2) && (a.1.2 != a.2.1)

def mismatch (j k : Fin 18) : Gate := xorGate (.pin j) (.pin k)

def panel : Lead := (fun _ => .cross .blank,fun _ =>
  Seeker.Test231.allOf (mismatch 4 17).expr (mismatch 8 13).expr)

def test : Local := (wireAt panel).append (Astra.RawCrossed316.query 0)

end Astra.JointContact316
