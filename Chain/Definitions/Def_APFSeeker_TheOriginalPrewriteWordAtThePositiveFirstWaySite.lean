/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_TheOriginalPrewriteWordAtThePositiveFirstWaySite
title: The original first-way flight and its positive making before the serving word
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on joint service and continuation, the original first-way grid clock, native side making, and the complete original serving word.
status: A chosen experiment in the supplied original B06 world.
statement: The first-way flight has six ticks, with a positive making after tick one. The original serving word then runs on the prepared room. Each cut names the room obtained by the indicated native actions.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_SharedWordsFromCheckBodies

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open APFMark.Inside (twoModulators)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room)
open Seeker.Derivation (sameWord)

namespace Seeker.Pre128

def site1 : V3 := ⟨0,1,0⟩
abbrev c1 : Ctx := ((1,0),twoModulators)
abbrev c2 : Ctx := ((2,0),twoModulators)

def t0 : Fr gTwo c1 := .grid _ (.tick1 (0,0))
def t1 : Fr c1 c2 := .grid _ (.tick1 (1,0))
def t2 : Fr c2 gTwo := .grid _ (.tick1 (2,0))
def make : Fr c1 c1 := .grid _ (.mk (1,0) true site1 true)
def key : Rec gTwo := .inl (TiedGrid.wayRec true (1,0) site1 true)

def preword : Word Fr gTwo gTwo :=
  .cons t0 (.cons make (.cons t1 (.cons t2 (.cons t0 (.cons t1 (.single t2))))))

def word : Word Fr gTwo gTwo := preword.append sameWord.val.2

def atMake (b : Bool) (m : Memory) : St c1 :=
  act t0 (FirstPairRecord.start site b m)

def prepared (b : Bool) (m : Memory) : Room :=
  act t2 (act t1 (act t0 (act t2 (act t1 (act make (atMake b m))))))

def atPair (b : Bool) (m : Memory) : Room :=
  let three := fun (x : Room) =>
    act (.grid _ (.tick2 (0,2))) (act (.grid _ (.tick2 (0,1))) (act (.grid _ (.tick2 (0,0))) x))
  three (three (prepared b m))

def written (b : Bool) (m : Memory) : Room := act (writer site) (atPair b m)
def finished (b : Bool) (m : Memory) : Room := ServingMotion.finish (written b m)

end Seeker.Pre128
