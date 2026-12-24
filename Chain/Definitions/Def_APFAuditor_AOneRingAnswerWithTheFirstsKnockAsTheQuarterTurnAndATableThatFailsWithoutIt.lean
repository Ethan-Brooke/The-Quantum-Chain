/-
name: APFAuditor_AOneRingAnswerWithTheFirstsKnockAsTheQuarterTurnAndATableThatFailsWithoutIt
title: A one-ring answer with the first's knock as the quarter turn, and a table that fails without it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 238, 21 December 2026, Closet auditor/238, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 first: the first's knock is the quarter turn of the answer. like: both turned give a half turn. cov: the second's knock and the changing over act by fixed turns. live: two knocks are told from none. shiftedRow: the table of the control.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AOneRingAnswerOnWhichTheSecondsKnockAndTheChangingOverActByFixedTurns
import Theorems.Thm_APFAuditor_if_the_seconds_knock_and_the_changing_over_each_act_on_a_one_ring_answer_by_a_fixed_turn_the_changing_over_does_nothing_and_the_answer_is_the_product

set_option autoImplicit false

namespace Seeker.Audit238

open Seeker.Audit237 Seeker.Audit236 Seeker.Cancel321 Seeker.Cycle326

open Seeker.Pack320 Seeker.Meet317 Seeker.Close318 Seeker.Trial320

open Seeker.Effects321 Seeker.Duty321 Seeker.Dispatch

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316

open APFSib.JointSheets

/-- Separate the supplied first action from the two-member claim. -/
def first (R : Pattern → Signs) := ∀ a b, R (spin a,b) = spin (R (a,b))

def like (R : Pattern → Signs) := ∀ a b, R (spin a,spin b) = spin (spin (R (a,b)))

def cov (R : Pattern → Signs) := ∃ d e, carries R d e

def live (R : Pattern → Signs) := R (base,Cycle326.two) ≠ R (base,base)

variable {R : Pattern → Signs}

/-- The original first hand cannot be omitted when translating the wording.
    Shift just the relative displacement one sector. -/
def shiftedRow (p : Pattern) :=
  if p.1 = spin p.2 then spin (phase p) else phase p

end Seeker.Audit238
