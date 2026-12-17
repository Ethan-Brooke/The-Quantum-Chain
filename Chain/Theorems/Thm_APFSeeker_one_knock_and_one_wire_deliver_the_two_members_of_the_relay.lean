/-
APF Foundation Ledger — private research, Seeker 196
name: APFSeeker_one_knock_and_one_wire_deliver_the_two_members_of_the_relay
title: The native second knock and a projection wire store both of the relay members
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, native Trial150, Sib 495 Part 10 and record 155. Supplied original receiver.
status: Proved for private research on the stated readings.
statement: The identities refer to eight separate cells and to the two serial uses of numOfTwo, with one fixed switch and no choice of input-dependent wiring.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No independent receiver creation.
-/
import Theorems.Thm_APFSeeker_the_receiver_routes_eight_forms_and_switches_the_original_output_twice
import Definitions.Def_APFSib_RoomsAndFamiliesTheRawTwoRingReadingAFamilysNumberAsASumOfThemTheTwoRoomsACoinSplitsAPlaceIntoAndTheConjugationT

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
open APFSib.Undoing (splitA splitB)

theorem cutRead {a : Pair} {s : Room} (h : paired s a) (k : Fin 2) (i : Fin 8) :
    coord s (Timed150.j k i) = signZ (eight (if k = 0 then a.1 else a.2) i) := by
  have atK : context89 s.2 k = (input (if k = 0 then a.1 else a.2),
      eight (if k = 0 then a.1 else a.2)) := by
    fin_cases k
    · exact h.1
    · exact h.2
  exact congrArg signZ ((Timed150.rawGate k i s).trans (congrFun (congrArg Prod.snd atK) i))

theorem oppositeGates : ∀ p : Fin 4,
    signZ (eight (p+1) 3) = -signZ (eight p 7) ∧
    signZ (eight (p+1) 7) = signZ (eight p 3) ∧
    signZ (eight (p+1) 2) = signZ (eight p 7) ∧
    signZ (eight (p+1) 6) = -signZ (eight p 3) := by decide +kernel

theorem copySigns (t : Room) :
    reading (moved tap t) = ⟨coord t 4, coord t 8, coord t 4, coord t 8⟩ ∧
    backSigns (moved tap t) = ⟨coord t 13, coord t 17, coord t 12, coord t 16⟩ :=
  ⟨rfl,rfl⟩

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem delivered (h : served C hr b w s a) :
    reading (bank s) = splitA (reading s) ∧
    backSigns (bank s) = splitB (reading s) := by
  have ctx : paired (after 1 s) (a.1,a.2+1) := (Frame194.secondPaid h).2.2
  obtain ⟨r,x,y,z⟩ := oppositeGates a.2
  rw [Frame194.readAt s a h.2.2,bank,(copySigns _).1,(copySigns _).2]
  exact ⟨Num4.ext (cutRead ctx 0 3) (cutRead ctx 0 7) (cutRead ctx 0 3) (cutRead ctx 0 7),
    Num4.ext ((cutRead ctx 1 3).trans r) ((cutRead ctx 1 7).trans x)
      ((cutRead ctx 1 2).trans y) ((cutRead ctx 1 6).trans z)⟩

theorem onPorts (h : served C hr b w s a) :
    members (bank s) = [splitA (reading s),splitB (reading s)] ∧
    reading (moved flip (bank s)) = splitB (reading s) ∧
    backSigns (moved flip (bank s)) = splitA (reading s) := by
  obtain ⟨ha,hb⟩ := delivered h
  exact ⟨by rw [members,ha,hb],(shown _).1.trans hb,(shown _).2.trans ha⟩

theorem genuinePair (h : served C hr b w s a) :
    reading (bank s) = Frame194.vector (a.1,a.1) ∧
    backSigns (bank s) = Frame194.vector (a.2+1,a.2+3) := by
  have rot : ∀ p : Fin 4, signZ (eight (p+3) 3) = signZ (eight p 7) ∧
      signZ (eight (p+3) 7) = -signZ (eight p 3) := by decide +kernel
  rw [(delivered h).1,(delivered h).2,Frame194.readAt s a h.2.2]
  exact ⟨rfl,Num4.ext (oppositeGates a.2).1.symm (oppositeGates a.2).2.1.symm
    (rot a.2).1.symm (rot a.2).2.symm⟩

end Seeker.Relay196
