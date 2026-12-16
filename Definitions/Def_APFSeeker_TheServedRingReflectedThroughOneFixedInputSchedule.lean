/-
APF Foundation Ledger — private research, Seeker 193
name: APFSeeker_TheServedRingReflectedThroughOneFixedInputSchedule
title: An input schedule for reflecting four phases and two ways to run the ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 190 and 192 on the original served ring. Sib 490 motivated the question. No grid walk or space transformation is identified with this operation.
statement: The same schedule is relative to the entering drive. The two comparison words each consist of actual ring operations.
-/
import Theorems.Thm_APFSeeker_the_backward_word_works_at_every_held_phase_of_the_same_original_service

set_option autoImplicit false

namespace Seeker.Reflection193

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room)
open Seeker.Domain089 (context89)
open Seeker.Interface149 (input eight)
open Seeker.Trial150 (LocalWord home Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Time185 APFOne.TurnWriter
open APFSib.EightMarks (Net HalfTurn e4Net)
open Seeker.Source190 (ordinary drawing possible)
open Seeker.Withdraw191 (joined cutPaid otherCut sameFuture)
open Seeker.Revive192

def flipLevels : List Bool := [true,false,false,true,false,true,true,true,true,true]

def flipWord : LocalWord := schedule false flipLevels

def flipRoom (s : Room) : Room := target s false flipLevels

def moveWord (rev : Bool) : LocalWord := if rev then back else forward

def moveRoom (rev : Bool) (s : Room) : Room := if rev then previous s else successor s

def repeatWord (rev : Bool) (w : LocalWord) : ℕ → LocalWord
  | 0 => w
  | n+1 => (repeatWord rev w n).append (moveWord rev)

def repeatRoom (rev : Bool) (s : Room) : ℕ → Room
  | 0 => s
  | n+1 => moveRoom rev (repeatRoom rev s n)

def shift (rev : Bool) (p : Fin 4) : ℕ → Fin 4
  | 0 => p
  | n+1 => shift rev p n + (if rev then 3 else 1)

def alternative : Net 8 := drawing {none,some 7} {some 0,some 2} {some 1,some 4,some 7}

def reflects (w : Net 8) (u : List Bool) : Prop :=
  ∀ p : Fin 4, follow w (eight p) (u.map (fun b => xor (input p) b)) = eight (1-p) ∧
    xor (input p) (side false u) = input (1-p)

end Seeker.Reflection193
