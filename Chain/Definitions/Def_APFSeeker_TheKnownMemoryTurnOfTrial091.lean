/-
APF Foundation Ledger — definition candidate, 2026-12-10
name: APFSeeker_TheKnownMemoryTurnOfTrial091
title: The coupled knock and fixed wire on the prescribed trial memory
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 105, Compensated105.lean, and record 161 on trial 091.
status: The four original definitions on the staged tree.
statement: The fixed wire writes a given raw memory. The word runs the native knock and then this wire. Its target turns the field by i.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_SharedWordsFromCornerScalar
import Definitions.Def_APFSeeker_SharedWordsFromContactGate
import Definitions.Def_APFSeeker_SharedWordsFromDispatchGuard
import Definitions.Def_APFSeeker_SharedWordsFromTurnWriter

set_option autoImplicit false

open LawsOfForm APFMark.Inside APFPaper1.Continuation
open APFOne APFOne.TurnWriter
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room)

namespace Seeker.Compensated105

/-- An expression for each original raw form, fixed before the word executes. -/
def fixedWire (m : Memory) : Wire twoModulators.dims :=
  (fun i => embed (m.1 i), fun j => embed (m.2 j))

/-- The native fragment writes the prescribed listed forms and interiors. -/
def setFixed (m : Memory) : Word Fr gTwo gTwo :=
  Word.single (.marks (0,0) (.wire twoModulators (fixedWire m)))

/-- The original coupled knock followed by the fixed marks fragment. -/
def turnFixed (m : Memory) : Word Fr gTwo gTwo := .cons knock (setFixed m)

/-- Multiply the whole field by i with the book and raw memory held fixed. -/
def turned (x : Room) : Room := CornerScalar.state (0,1) x

end Seeker.Compensated105
