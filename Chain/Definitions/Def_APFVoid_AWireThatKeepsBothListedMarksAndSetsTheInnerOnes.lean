/-
name: APFVoid_AWireThatKeepsBothListedMarksAndSetsTheInnerOnes
title: A wire that keeps both listed marks and sets the inner ones
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 042, durability, cancellation and how often the members meet on 096 (Closet void/durability-096), 23 December 2026, 15:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Setting, shield, run, out, clear. By a question for each inner mark.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ARunClearedAfterTheFirstMeeting
import Theorems.Thm_APFVoid_A_run_that_makes_only_the_first_of_the_four_meetings_and_is_then_cleared_gives_a_sign_that_changes_at_every_common_turn_and_does_not_cancel_a_member_with_its_reverse

set_option autoImplicit false

noncomputable section

namespace Astra.Shield096

open APFPaper1.Continuation APFOne LawsOfForm

open APFMark.Inside (Wire twoModulators runWire sideAt)

open OccupiedFlight (charge)

open Seeker.Dispatch (Room)

open EmissionMultiplicity (W kept)

open HeldPortGate (applyWire acted)

open NativeGuard096 (data choose mux)

open PortGate093 (flag)

abbrev Setting := Fin 18 → Expr

def shield (e : Setting) : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j =>
    choose (.var 0) (choose (.var 1) (e j) (.var (2+j.val))) (.var (2+j.val)))

def run (e : Setting) := applyWire (shield e)

def out (e : Setting) (s : Room) := acted (shield e) s

def clear : Setting := fun j => embed (kept.2.2 j)

end Astra.Shield096
