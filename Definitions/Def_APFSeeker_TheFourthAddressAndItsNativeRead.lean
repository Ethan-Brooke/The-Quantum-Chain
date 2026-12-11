/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_TheFourthAddressAndItsNativeRead
title: The addressed book entry and its matching reading word
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the original tied grid and Seeker 117.
status: On the supplied original world.
statement: The first clock phase of the existing positive second-way test fixes the grid book address and native reading fragment.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheClockCutsAndExtremeSupportOfTheOriginalFlight

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open Seeker.Dispatch (Room)

namespace Seeker.Record119

/-- The native grid address inside the existing fourth paid key. -/
def entry (q : V3) : TiedGrid.Rc := TiedGrid.wayRec false (0,0) q true

/-- The value of this address in the original receiver's book. -/
def bit (q : V3) (y : Room) : Bool := y.1.1 (entry q)

/-- Read the entry the positive second-way probe at aligned clock writes. -/
def read (q : V3) : Word Fr gTwo gTwo :=
  .single (.grid _ (.rd (0,0) false q true))

/-- A positive finite sequence of native reads; zero counts the initial read itself. -/
def reads (q : V3) : ℕ → Word Fr gTwo gTwo
  | 0 => read q
  | n+1 => (reads q n).append (read q)

/-- The room left by the existing positive test when it runs. -/
def written (q : V3) (y : Room) : Room :=
  ((Function.update y.1.1 (entry q) true, TwoWaysGrid.madeF false q true y.1.2), y.2)

end Seeker.Record119
