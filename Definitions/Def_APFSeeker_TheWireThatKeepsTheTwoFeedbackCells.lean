/-
APF Foundation Ledger — definition candidate, 2026-12-10
name: APFSeeker_TheWireThatKeepsTheTwoFeedbackCells
title: A wire that retains both listed forms and both feedback forms
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The original two-modulator context, its cell wiring and the original marks fragment.
status: Chosen executable wire in the supplied world.
statement: The same wire retains each listed cell and both feedback cells and clears the eight other cells on each ring.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived.
-/
import Definitions.Def_APFOne_TheOccupantWhereTheCoupledStepLives

set_option autoImplicit false

namespace Seeker.Ring109

open APFPaper1.Continuation APFOne APFMark.Inside

/-- Retain each listed form and both feedback forms. Each ring's eight other cells are redrawn blank. -/
def retainFeedbackWire : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j => if j.val = 0 ∨ j.val = 9 then .var (2 + j.val) else .blank)

/-- The physical word that performs that redrawing at the original two places. -/
def retainFeedback : Word Fr gTwo gTwo :=
  Word.single (.marks (0,0) (.wire twoModulators retainFeedbackWire))

end Seeker.Ring109
