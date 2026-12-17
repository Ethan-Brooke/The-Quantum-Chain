/-
APF Foundation Ledger — private research, Seeker 194
name: APFSeeker_the_two_held_readings_carry_the_frame_and_exchange_the_two_relays
title: The original two-ring reading carries the frame and the relay reversal
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib's Undoing.frame and relayBack, the original numOfTwo sign reading, Seeker 132 and 193. Original receiver only. No spatial field installation or inverse for a making.
status: Proved for the stated private research scope.
statement: Exact sign equalities and an obstruction to absorbing a bare relay output into one two-ring reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheFrameOnTheTwoOriginalRingsAndTheOppositeEndpointReadings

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

theorem readAt (s : Room) (a : Pair) (h : paired s a) : reading s = vector a := by
  have l : readsCell (firstOf s.2) = (input a.1,eight a.1) := h.1
  have r : readsCell (secondOf s.2) = (input a.2,eight a.2) := h.2
  unfold reading numOfTwo
  rw [l,r]
  rfl

theorem vectorFaithful : Function.Injective vector := by
  have check : ∀ p q : Fin 4,
      signZ (eight p 3) = signZ (eight q 3) →
      signZ (eight p 7) = signZ (eight q 7) → p = q := by decide +kernel
  intro a b e
  exact Prod.ext (check _ _ (congrArg Num4.r e) (congrArg Num4.x e))
    (check _ _ (congrArg Num4.y e) (congrArg Num4.z e))

theorem spinLaw (a : Pair) : vector (spin a) = frame (vector a) := by
  have e : ∀ p : Fin 4, signZ (eight (p+1) 3) = -signZ (eight p 7) ∧
      signZ (eight (p+1) 7) = signZ (eight p 3) := by decide +kernel
  exact Num4.ext rfl rfl (e a.1).1 (e a.1).2

theorem reverseLaw (a : Pair) : vector (opposite a) = reverseEnds (vector a) := by
  have e : ∀ p : Fin 4, signZ (eight (1-p) 3) = signZ (eight p 3) ∧
      signZ (eight (1-p) 7) = -signZ (eight p 7) ∧
      signZ (eight (0-p) 3) = -signZ (eight p 7) ∧
      signZ (eight (0-p) 7) = -signZ (eight p 3) := by decide +kernel
  exact Num4.ext (e a.1).1 (e a.1).2.1 (e a.2).2.2.1 (e a.2).2.2.2

theorem frameSquare (q : Num4) : frame (frame q) = iTurn q := by
  simp [frame, iTurn, APFPaper6.TurnRule3.turnInPlace, APFPaper6.TurnRule3.qmul]

theorem reversal (q : Num4) :
    reverseEnds (reverseEnds q) = q ∧
    reverseEnds (relay (reverseEnds q)) = relayBack q ∧
    reverseEnds (relayBack (reverseEnds q)) = relay q := by
  constructor
  · simp [reverseEnds]
  constructor <;> ext <;> simp [reverseEnds,relay,relayBack] <;> ring

private theorem noSum (x y z : Bool) : signZ x ≠ signZ y + signZ z := by
  cases x <;> cases y <;> cases z <;> decide +kernel

private theorem noDiff (x y z : Bool) : signZ x ≠ signZ y - signZ z := by
  cases x <;> cases y <;> cases z <;> decide +kernel

theorem outside (s t : Room) :
    reading t ≠ relay (reading s) ∧ reading t ≠ relayBack (reading s) := by
  constructor
  · intro h
    exact noDiff _ _ _ (congrArg Num4.r h)
  · intro h
    exact noSum _ _ _ (congrArg Num4.r h)

end Seeker.Frame194
