/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_TheSecondWayPrewriteReturnFromItsSeparatedPositiveSite
title: A positive second-way making between seven outbound ticks and five further ticks before original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on concatenated execution and joint service, the original second-way grid clock and native positive side making.
status: A chosen experiment in the supplied original B06 world.
statement: Two three-tick flights and one more second-way tick precede the positive making. Five further ticks return the clock to its original phase for the unchanged original serving word. The room cuts use native actions.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_SharedWordsFromCheckBodies
import Definitions.Def_APFSeeker_TheClockCutsAndExtremeSupportOfTheOriginalFlight

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room)
open Seeker.Derivation (sameWord)
open Seeker.TickOrbit101 (clock tick)

namespace Seeker.Match128

def source : V3 := ⟨0,1,2⟩
abbrev t0 := tick .first
abbrev t1 := tick .second
abbrev t2 := tick .third
def make : Fr (clock .second) (clock .second) := .grid _ (.mk (0,1) false source true)
def key : Rec gTwo := .inl (TiedGrid.wayRec false (0,1) source true)
abbrev firstSix := Coupling.motion

def lastSix : Word Fr gTwo gTwo :=
  .cons t0 (.cons make (.cons t1 (.cons t2 (.cons t0 (.cons t1 (.single t2))))))

def preword : Word Fr gTwo gTwo := firstSix.append lastSix
def word : Word Fr gTwo gTwo := preword.append sameWord.val.2

def six (s : Room) : Room := act t2 (act t1 (act t0 (act t2 (act t1 (act t0 s)))))
def atSix (b : Bool) (m : Memory) : Room := six (FirstPairRecord.start site b m)
def atMake (b : Bool) (m : Memory) : St (clock .second) := act t0 (atSix b m)
def prepared (b : Bool) (m : Memory) : Room :=
  act t2 (act t1 (act t0 (act t2 (act t1 (act make (atMake b m))))))
def atPair (b : Bool) (m : Memory) : Room := six (prepared b m)
def written (b : Bool) (m : Memory) : Room := act (writer site) (atPair b m)
def finished (b : Bool) (m : Memory) : Room := ServingMotion.finish (written b m)

end Seeker.Match128
