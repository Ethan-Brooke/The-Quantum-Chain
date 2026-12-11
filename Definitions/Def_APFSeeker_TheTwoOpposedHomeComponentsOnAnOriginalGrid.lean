/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_TheTwoOpposedHomeComponentsOnAnOriginalGrid
title: The opposed components used by the original home writer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original whole-word admission, original grid fragments, Sib 325 item 3.
status: On the stated original grid domain and resource account.
statement: The two native opposed basis joints and the six-tick writer reading preserve both incoming complex entries.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_SharedWordsFromLocalInlet
import Definitions.Def_APFSeeker_SharedWordsFromWriterBoundary

set_option autoImplicit false
namespace Seeker.Home100

open APFPaper6 APFPaper6.TwoWays APFPaper6.TwoWaysGrid
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (site)

/-- The single-entry native joint for the upper or lower opposed slot. -/
def opposedBasis (lower : Bool) : Joint2 :=
  if lower then (⟨0,0,0,0⟩,⟨1,0,0,0⟩) else (⟨0,0,1,0⟩,⟨0,0,0,0⟩)

/-- The actual opposed reading at the end of two three-tick flights. -/
def twoFlightReading (F : JField) := gainPair false (fly (fly F) site site)

end Seeker.Home100
