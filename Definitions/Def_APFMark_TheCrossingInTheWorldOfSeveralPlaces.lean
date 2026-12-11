/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_TheCrossingInTheWorldOfSeveralPlaces
title: The crossing brought into the world of several places: what a process makes of a state, the crossing at a place as a perturbation, a protocol's answer to it, the held states at an interface, the run of a wave, and the hop that crosses one place and sets a mark at another
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 06:39 Pacific time ("Yes"), given to this seat's question "Shall I
 bring the crossing and the wave into this world next?" A direction. No ruling.
 CONSULTED FIRST. Def_APFMark_TheWorldOfSeveralPlaces (this seat's, pass 197), whose data these
 definitions are added to and do not change. Def_APFMark_TheWaveInMarksAndRunsOfSteps (this seat's, pass
 192), where a response was typed as a strike followed by an answer; the same shape is kept here.
 Def_APFPaper1_Enforce_MaintainsAgainst and Def_APFPaper1_Enforce_HoldingIsDrawing (this seat's, pass
 184 and 188) for what the responses are typed against.
status: SUPPLIED. Every item is a TYPING CHOICE of this seat and none is ruled. Supplied: that the
 perturbations are the crossings, each at one place, and strike everything drawn at that place; that a
 protocol answers by being set beside what the perturbation leaves, at each place; that the held states
 at an interface are those marked at the carried places and at no other; that the hop is the process
 that crosses one place and sets a mark beside another. NOT SAID: that perturbations are crossings in
 the framework, or that an answer is a second drawing of the protocol's marks.
statement: definitions only, and no claim.
contents: runProc: what a process makes of a state. crossAt: the crossing at one place. crossingsAt: the
 crossings at the places of a set. markAt, markingsAt: the setting of a mark beside a place, for a
 contrast. answered: where a state ends when a perturbation strikes it and a
 protocol answers. heldAt: the held states at an interface. reads: how a distinction reads a state.
 waveRun: a state struck at one place and answered, again and again. hop: the process that crosses one
 place and sets a mark beside another.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFMark_TheWorldOfSeveralPlaces

set_option autoImplicit false
namespace APFMark.Places

open LawsOfForm
open APFMark.OnePlace (setBeside)

/-- What a process makes of a state: at each place, what its arrangement with a place left open makes
of what is drawn there. -/
def runProc (g : Nat) (c : Proc g) (x : Row g) : Row g := fun i => fill (c i) (x i)

/-- The crossing at one place: everything drawn there is crossed, and every other place is left. -/
def crossAt (g : Nat) (i : Fin (g + 1)) (x : Row g) : Row g :=
  fun j => if j = i then Form.cross (x j) else x j

/-- The crossings at the places of a set. -/
def crossingsAt (g : Nat) (T : Finset (Fin (g + 1))) : Set (Row g → Row g) :=
  {t | ∃ i ∈ T, t = crossAt g i}

/-- The setting of a mark beside what is drawn at one place. Typed for a contrast: a perturbation that
can add a mark and cannot turn a marked side over. -/
def markAt (g : Nat) (i : Fin (g + 1)) (x : Row g) : Row g :=
  fun j => if j = i then Form.beside marked (x j) else x j

/-- The settings of a mark beside a place, one for each place of a set. -/
def markingsAt (g : Nat) (T : Finset (Fin (g + 1))) : Set (Row g → Row g) :=
  {t | ∃ i ∈ T, t = markAt g i}

/-- Where a state ends when a perturbation strikes it and a protocol answers: the protocol is set
beside what the perturbation leaves. -/
def answered (g : Nat) (p : {c : Proc g // c ∈ protocols g}) (t : Row g → Row g) (x : Row g) :
    Row g := runProc g p.val (t x)

/-- The held states at an interface: those marked at the carried places and at no other. -/
def heldAt (g : Nat) (H : Finset (Fin (g + 1))) (x : Row g) : Prop :=
  ∀ i, value (x i) = true ↔ i ∈ H

/-- How a distinction reads a state. -/
def reads (g : Nat) (d : {d : Row g → Bool // Delta g d}) (x : Row g) : Bool := d.val x

/-- A state struck by the crossing at one place and answered by a protocol, again and again. -/
def waveRun (g : Nat) (p : {c : Proc g // c ∈ protocols g}) (i : Fin (g + 1)) (x : Row g) :
    Nat → Row g
  | 0 => x
  | j + 1 => answered g p (crossAt g i) (waveRun g p i x j)

/-- The hop from one place to another: it crosses the first and sets a mark beside the second. -/
def hop (g : Nat) (i k : Fin (g + 1)) : Proc g :=
  fun j => if j = i then Hole.under Hole.here else if j = k then setBeside marked else Hole.here

end APFMark.Places
