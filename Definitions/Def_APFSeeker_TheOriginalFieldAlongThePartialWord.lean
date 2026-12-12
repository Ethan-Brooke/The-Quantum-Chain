/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_TheOriginalFieldAlongThePartialWord
title: The original two-way field along its six ticks and midpoint making
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The original joint grid and the partial word of Paper 5's two-place example.
status: Field expressions for the selected positive first-way corner on the supplied original trial.
statement: Each field expression uses the ordinary second-way tick or making on the aligned sequence.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TheMarkOfThePair

set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid

namespace Seeker.Field125

def projected : TwoWays.Joint2 := (⟨4,0,0,0⟩,⟨0,0,0,0⟩)

def mid (q : V3) : V3 := MarkGrid.ahead 1 q

def first (F : JField) : JField := tickSecond 1 F

def tail (F : JField) : JField :=
  tickSecond 0 (tickSecond 2 (tickSecond 1 (tickSecond 0 (tickSecond 2 F))))

def beforeClose (q : V3) (F : JField) : JField := tail (madeSecondF (mid q) true (first F))

end Seeker.Field125
