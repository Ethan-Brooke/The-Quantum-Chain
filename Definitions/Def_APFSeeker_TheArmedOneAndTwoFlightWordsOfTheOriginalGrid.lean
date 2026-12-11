/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_TheArmedOneAndTwoFlightWordsOfTheOriginalGrid
title: The armed one- and two-flight return words of the original serving process
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original whole-word admission, original grid fragments, Sib 325 item 3.
status: On the stated original grid domain and resource account.
statement: A native wire exchanges listed and interior cell zero, and the positive guard tests the reached listed cell. The two candidate words specify their entire physical histories.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheWordsOfTheCompact097Certificate
import Definitions.Def_APFSeeker_SharedWordsFromServiceLocal92

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne APFOne.OccupiedFlight APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open APFOne.LoadedInlet (fly)
open Seeker.Service097 (LocalWord)
open Seeker.Dispatch (Room)
open Seeker.Derivation (sameWord)
open Seeker.Lineage091 (flightWord91 move91)
open APFMark.Inside LawsOfForm

namespace Seeker.Orbit101

/-- The room reached by repeated aligned flights, with its starting book and marks. -/
def room101 (n : ℕ) (y : Room) : Room := ((y.1.1,(fly^[n]) y.1.2),y.2)

end Seeker.Orbit101

namespace Seeker.Order102

/-- The possible predecessor indices of the one- and two-flight cuts. -/
def previous102 (second : Bool) : ℕ := if second then 1 else 0

/-- For these two cuts the same bare home writer and the same flight occur in the two orders. -/
def order102 (writeFirst : Bool) : LocalWord :=
  let readHome := Word.single (writer site)
  if writeFirst then readHome.append flightWord91 else flightWord91.append readHome

end Seeker.Order102

namespace Seeker.ParityControl105

/-- Swap the listed place zero with its inner cell through the native wire language. -/
def swapWire : Wire twoModulators.dims :=
  (fun i => if i = 0 then .var 2 else .var i.val,
   fun j => if j = 0 then .var 0 else .var (2+j.val))

/-- The reached raw memory of this exchange. -/
def swapMem (m : Seeker.Contact.Memory) : Seeker.Contact.Memory :=
  (fun i => if i = 0 then m.2 0 else m.1 i,
   fun j => if j = 0 then m.1 0 else m.2 j)

/-- Swapping the two mark cells leaves the complete grid in place. -/
def swapRoom (x : Room) : Room := (x.1,swapMem x.2)

/-- One physical marks fragment implements the exchange. -/
def swapWord : LocalWord := Word.single (.marks (0,0) (.wire twoModulators swapWire))

/-- One original three-tick flight followed by the exchange. -/
def lap : LocalWord := flightWord91.append swapWord

/-- The named forward history up to the selected cut. -/
def laps (b : Bool) : LocalWord := if b then lap.append lap else lap

/-- Full room at the end of the chosen physical flight history. -/
def atCut (b : Bool) (y : Room) : Room :=
  if b then Seeker.Orbit101.room101 2 y else swapRoom (Seeker.Orbit101.room101 1 y)

/-- Selected mark values before the forward flights. -/
def armed (y : Room) : Prop := value (y.2.1 0) = true ∧ value (y.2.2 0) = false

/-- Native positive test of the listed cell zero. -/
def test : LocalWord := Word.single (.marks (0,0) (.read twoModulators 0))

/-- The first arm exchanges the cells once more before reading. -/
def prep (action : Bool) : LocalWord := if action then .nil _ else swapWord

/-- The room reached by the guard's preparatory exchange or identity. -/
def prepared (action : Bool) (r : Room) : Room := if action then r else swapRoom r

/-- The complete guard of each candidate. -/
def guardWord (action : Bool) := (prep action).append test

/-- A successful guard proceeds through the corresponding two-fragment order. -/
def guardedTail (action : Bool) := (guardWord action).append (Seeker.Order102.order102 action)

/-- The entire candidate word, starting with the unmodified original serving protocol. -/
def guardedWhole (b action : Bool) : LocalWord :=
  sameWord.val.2.append ((laps b).append (guardedTail action))

end Seeker.ParityControl105
