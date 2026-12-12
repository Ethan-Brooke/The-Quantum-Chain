/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_TheOtherWaysClosingRead
title: The first way's native closing make and read at an aligned position
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The original OneWorld grid constructors, the first-way making, and Paper 1 Supplement v9.28 on whole histories.
status: Named operations of the original supplied B06 world.
statement: A first-way side is made at its own address and its positive book entry is read at that address.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheFourthAddressAndItsNativeRead

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open Seeker.Dispatch (Room)

namespace Seeker.Close124

def entry (p : V3) (s : Bool) := TiedGrid.wayRec true (0,0) p s

def key (p : V3) (s : Bool) : Rec gTwo := Sum.inl (entry p s)

def close (p : V3) (s : Bool) : Word Fr gTwo gTwo :=
  .cons (.grid _ (.mk (0,0) true p s)) (.single (.grid _ (.rd (0,0) true p s)))

def result (p : V3) (s : Bool) (z : Room) : Room :=
  ((Function.update z.1.1 (entry p s) true, TwoWaysGrid.madeFirstF p s z.1.2), z.2)

end Seeker.Close124
