/-
APF Foundation Ledger — private research, Seeker 194
name: APFSeeker_TheFrameOnTheTwoOriginalRingsAndTheOppositeEndpointReadings
title: Two held rings read through the frame and through a reversal of the endpoint signs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib's Undoing.frame and relayBack, the original numOfTwo sign reading, Seeker 132 and 193. Original receiver only. No spatial field installation or inverse for a making.
status: Definition for private research.
statement: A fixed exchange of the two interiors, a knock and a word of the original feedback schedules. Neither list cell is exchanged.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_reflecting_the_served_ring_at_both_ends_reverses_every_finite_number_of_knocks
import Definitions.Def_APFSib_UndoingATickThroughLinksTheWalkBackAFrameAtEachPlaceAndTwoAxesExchanged

set_option autoImplicit false

namespace Seeker.Frame194

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFMark.Inside (twoModulators numOfTwo signZ firstOf secondOf readsCell Wire)
open APFPaper6.TurnRule3 (Num4)
open APFPaper6.MarkWorld (relay)
open APFSib.Undoing (frame relayBack)
open APFSib.Links (iTurn)
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (input eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Withdraw191 (joined sameFuture)
open Seeker.Revive192 (previous back)
open Seeker.Reflection193 (flipRoom flipWord)
open Seeker.Cells151 (residual)

abbrev Pair := Fin 4 × Fin 4

def paired (s : Room) (a : Pair) : Prop := atPhase 0 s a.1 ∧ atPhase 1 s a.2

def reading (s : Room) : Num4 := numOfTwo (firstOf s.2) (secondOf s.2)

def vector (a : Pair) : Num4 :=
  ⟨signZ (eight a.1 3), signZ (eight a.1 7), signZ (eight a.2 3), signZ (eight a.2 7)⟩

def spin (a : Pair) : Pair := (a.2,a.1+1)

def opposite (a : Pair) : Pair := (1-a.1,0-a.2)

def reverseEnds (q : Num4) : Num4 := ⟨q.r,-q.x,-q.z,-q.y⟩

def exchangeWire : Wire twoModulators.dims :=
  (fun i => .var i.val,fun j => .var (2 + (j.val+9)%18))

def exchangeWord : LocalWord := .single (.marks (0,0) (.wire twoModulators exchangeWire))

def exchangeRoom (s : Room) : Room :=
  (s.1, s.2.1, fun j => s.2.2 ⟨(j.val+9)%18, Nat.mod_lt _ (by decide)⟩)

def mirrorWord : LocalWord := exchangeWord.append (nativeWord 1)

def mirror (s : Room) : Room := after 1 (exchangeRoom s)

def across (w : LocalWord) : LocalWord :=
  ((((w.append flipWord).append exchangeWord).append flipWord).append back).append exchangeWord

def reversed (s : Room) : Room :=
  exchangeRoom (previous (flipRoom (exchangeRoom (flipRoom s))))

def runFrame (w : LocalWord) : ℕ → LocalWord
  | 0 => w
  | n+1 => (runFrame w n).append mirrorWord

def served (C : NNReal) (hr : Respects C) (b : Bool) (w : LocalWord) (s : Room) (a : Pair) : Prop :=
  Complete C hr b w s ∧ (∀ i, value (s.2.1 i) = true) ∧ paired s a

end Seeker.Frame194
