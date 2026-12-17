/-
APF Foundation Ledger — private research, Seeker 198
name: APFSeeker_the_original_drive_forms_retain_both_openings_as_syntax
title: The two drive forms at the ordinary finish encode the true opening bits as raw syntax
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 501, Seeker 197, the native B06 kept fragment, E4 wires and typed execution.
statement: The two drive forms at the ordinary finish encode the true opening bits as raw syntax. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_WhatTheRelayKeepsAndAnOptionalDisplayOfBothOpenings

set_option autoImplicit false

namespace Seeker.Kept198

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFMark.Inside (twoModulators signZ Wire runWire drawCell)
open APFPaper6.TurnRule3 (Num4 weight)
open APFPaper6.MarkWorld (relay SideOpen partOn)
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89)
open Seeker.Interface149 (input eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Frame194 (Pair paired reading served vector)
open Seeker.Relay196 (bank members present reopened recoverWire)
open APFSib.Undoing (famSum)
open APFOne.RelativeRead (eqE)
open Seeker.Split150 (tick)

open Seeker.Drive197
open Seeker.Relay196 (send tap storeWord recoverWord)
open Seeker.Cells151 (residual readCell bit)

theorem driveFixed (k : Fin 2) (s : Room) :
    terms (advance k s) = terms s := by
  fin_cases k <;> rfl

theorem rawTrace (s : Room) : terms (response s) = openings s := by
  rw [response,driveFixed,driveFixed]
  change (value (drawCell (1,17) s.2 (gate true)),value (drawCell (1,17) s.2 (gate false))) = _
  rw [computed,computed]
  rfl

theorem earlier (s : Room) : terms (endRoom s) = openings (bank s) := rawTrace (bank s)

theorem invert (a : Pair) (v : Bool × Bool) :
    let undo := fun (x : Fin 4) (d : Bool) => if d then x-1 else x
    (undo (next a.1 v.1) v.1,undo (next (a.2+1) v.2) v.2 - 1) = a := by
  rcases a with ⟨p,q⟩
  rcases v with ⟨i,j⟩
  cases i <;> cases j <;> simp [next]

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem undo (h : served C hr b w s a) :
    let stop := cycle a
    let flags := terms (endRoom s)
    let undo := fun (x : Fin 4) (d : Bool) => if d then x-1 else x
    (undo stop.1 flags.1,undo stop.2 flags.2 - 1) = a := by
  dsimp only
  rw [earlier,openings,view h]
  exact invert a (lit true (relay (vector a)),lit false (relay (vector a)))

end Seeker.Kept198
