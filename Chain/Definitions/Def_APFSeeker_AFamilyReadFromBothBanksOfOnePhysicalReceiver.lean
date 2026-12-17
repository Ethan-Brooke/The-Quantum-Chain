/-
APF Foundation Ledger — private research, Seeker 196
name: APFSeeker_AFamilyReadFromBothBanksOfOnePhysicalReceiver
title: One endpoint with two native displays and the existing held representative of each sign pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, native Trial150, Sib 495 Part 10 and record 155. Supplied original receiver.
status: Proved for private research on the stated readings.
statement: The two contexts are functions of the reached marks alone. The second is selected by the executed reversible wiring. The held representative is a reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No independent receiver creation.
-/
import Theorems.Thm_APFSeeker_one_knock_and_one_wire_deliver_the_two_members_of_the_relay

set_option autoImplicit false

namespace Seeker.Relay196

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFMark.Inside (twoModulators numOfTwo signZ firstOf secondOf readsCell Wire)
open APFPaper6.TurnRule3 (Num4)
open APFPaper6.MarkWorld (relay)
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89)
open Seeker.Interface149 (input eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Frame194 (Pair paired reading served)
open APFOccupant.AnyRings (CtxN FamilyN waysN tallyN numN numN_parts a_familys_number_is_its_members_sum)
open Seeker.HeldEnd097 (reading97)
open APFPaper5.K1.SideAndRing (held)
open APFSib.Undoing (splitA splitB famSum famPlus Raw Family)

/-- Both views of the same installed memory. No source history argument. -/
def views (t : Room) : FamilyN 2 := [context89 t.2,context89 (moved flip t).2]

/-- The already defined representative of each pair of ring outputs. -/
def asHeld (c : CtxN 2) : CtxN 2 := fun i => RingTest.state (RingTest.readD (c i))

def represented (t : Room) : FamilyN 2 := (views t).map asHeld

def asGrid (g : Fin 2 → GaussianInt) : Num4 :=
  ⟨(g 0).re,(g 0).im,(g 1).re,(g 1).im⟩

def asPair (q : Num4) : Fin 2 → GaussianInt :=
  ![⟨q.r,q.x⟩,⟨q.y,q.z⟩]

end Seeker.Relay196
