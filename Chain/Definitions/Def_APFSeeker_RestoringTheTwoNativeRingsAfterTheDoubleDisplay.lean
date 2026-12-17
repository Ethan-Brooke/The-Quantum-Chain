/-
APF Foundation Ledger — private research, Seeker 196
name: APFSeeker_RestoringTheTwoNativeRingsAfterTheDoubleDisplay
title: Restoring the native rings after reading the two members
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, native Trial150, Sib 495 Part 10 and record 155. Supplied original receiver.
status: Proved for private research on the stated readings.
statement: The old second outputs are moved back. The two first-ring complementary gates are restored from their partners.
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

def recoverWire : Wire twoModulators.dims :=
  (fun i => .var i.val,fun j =>
    if j.val = 3 then .cross (.var 6) else
    if j.val = 7 then .cross (.var 10) else
    if j.val = 13 then .var 5 else
    if j.val = 17 then .var 9 else .var (2 + j.val))

def recoverWord : LocalWord := .single (.marks (0,0) (.wire twoModulators recoverWire))

def reopened (s : Room) : Room :=
  (s.1,APFMark.Inside.runWire twoModulators.dims recoverWire s.2)

end Seeker.Relay196
