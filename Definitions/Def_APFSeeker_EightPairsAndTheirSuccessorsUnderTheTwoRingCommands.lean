/-
APF Foundation Ledger — private research, Seeker 299
name: APFSeeker_EightPairsAndTheirSuccessorsUnderTheTwoRingCommands
title: Eight pairs and their successors under the two ring commands
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 10 v1.26, master f8615fb0, rows 1708, 1722, 1726–29, 3360–62, Sib 605, Auditor 219 and Seeker 298.
statement: The two transitions close the coded pairs up to equality. The destination index is immaterial when equality has been reached.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheTwoVisibleSignsTheThirdContactAndTheWholePaidTrial

set_option autoImplicit false

namespace Seeker.Timing299

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Domain089 (context89)
open Seeker.Prepare150 (reached atPhase)
open Seeker.Time185 (startLeg)
open Seeker.Origin188
open APFOne.ReturnTest APFOne.TurnWriter
open APFSib.E4Ring (ofCode rawMarks37)
open APFSib.Predictor (SameFuture)

/-- A closed relation for the two original observations. Codes use bit
    eight for the input. This proof uses no partition search. -/
def pairAt : Fin 8 → ℕ × ℕ :=
  ![(146,148),(255,238),(402,404),(150,148),(511,494),(390,388),(406,404),(134,132)]

def follows : Bool → Fin 8 → Fin 8
  | false => ![2,4,0,6,1,7,3,5]
  | true => ![3,0,5,0,0,0,0,0]

end Seeker.Timing299
