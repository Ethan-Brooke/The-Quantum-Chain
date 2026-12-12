/-
APF Foundation Ledger — definition candidate, 2026-12-10.
name: APFSeeker_TheWireThatMarksOneRingCellAndKeepsBothFeedbacks
title: A wire keeping the listed and feedback forms with cell two marked
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The two-modulator context and its original marks wire.
status: A chosen physical word in the supplied original world.
statement: Cells zero and nine and the two listed forms are copied. Cell two is marked and all other ring interiors are drawn blank.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFOne_TheOccupantWhereTheCoupledStepLives

set_option autoImplicit false
namespace Seeker.Ring109

open APFPaper1.Continuation APFOne APFMark.Inside

/-- Copy both feedback cells, draw a mark in the second interior cell of the first ring,
and draw every other ring interior blank. -/
def cellTwoWire : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j =>
    if j.val = 0 ∨ j.val = 9 then .var (2 + j.val)
    else if j.val = 2 then .cross .blank else .blank)

/-- The one original marks fragment carrying the chosen wire. -/
def cellTwoPrep : Word Fr gTwo gTwo :=
  Word.single (.marks (0,0) (.wire twoModulators cellTwoWire))

end Seeker.Ring109
