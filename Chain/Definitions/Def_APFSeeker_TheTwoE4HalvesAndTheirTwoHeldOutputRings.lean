/-
APF Foundation Ledger — private research, Seeker 309
name: APFSeeker_TheTwoE4HalvesAndTheirTwoHeldOutputRings
title: Exchanging the halves and making the same selection on both sides
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097, 308 and the E4 half turn.
statement: Exchanging the halves and making the same selection on both sides. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_rotating_the_members_together_is_weaker_here_than_rotating_their_sum
import Theorems.Thm_APFSeeker_the_the_original_eight_mark_half_turn_laws_statements_for_held_modulator_states

set_option autoImplicit false

namespace Seeker.Persistence309
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFOne.ReturnTest APFOne.TurnWriter
open APFMark.Inside (Wire twoModulators runWire sideAt)
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)
open Seeker.Five097 (packed97 bits97 raw97 read97)
open Seeker.Groups097 (family97 group97 sum97)
open Seeker.Kin097 (testedAt97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Service097 (LocalWord)
open Seeker.Held094 (setWord94 setMemory94)
open Seeker.Families090 (cellTest90)
open Seeker.RingTest (state)
open Seeker.Five097
open Seeker.Groups097 (entry97 members97 phaseClass97 exactClass97 total97 companions97)
open Seeker.Original097 (joint97)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Note156 (numbers)
open Seeker.Persistence308
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Held094 (bits94 memory94)

open APFMark.Inside

/-- Cells 0 and 9 are the two inputs. On the remaining two blocks use
the same exchange of the two halves of E4. -/
def perm (l r : Bool) (j : Fin 18) : Fin 18 :=
  if (if j.val < 9 then l else r) then
    (![0,5,6,4,3,1,2,8,7,9,14,15,13,12,10,11,17,16] : Fin 18 → Fin 18) j
  else j

def half (l r : Bool) : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j => .var (2+(perm l r j).val))

def move (l r : Bool) : LocalWord := Word.single (wire97 (half l r))

def turn (l : Bool) (x : D) : D := if l then rev x else x

/-- Equal settings report the second ring twice. On cancellation the
two outputs are opposite, ordered by the second input gate. -/
def pair (x y : D) : D × D :=
  if group97 x then (y,y) else
  if group97 y then (x,rev x) else (rev x,x)

def output (x y : D) := canonical97 (pair x y).1 (pair x y).2

def sourceCell (g h : Bool) (j : Fin 18) : Fin 18 :=
  if g then ⟨9+j.val%9,by omega⟩ else
    perm (if j.val < 9 then !h else h) false ⟨j.val%9,by omega⟩

def send (g h : Bool) : Wire twoModulators.dims :=
  (fun _ => eMarked,fun j => .var (2+(sourceCell g h j).val))

def readOut (g h : Bool) : LocalWord :=
  .cons (wire97 (guardWire97 g)) (.cons readGuard97
    (.cons (wire97 (guardSecond h)) (.cons readGuard97 (Word.single (wire97 (send g h))))))

def front (x y : D) (l r : Bool) : LocalWord :=
  ((setWord94 (state x) (state y)).append (move l r)).append (readOut (group97 x) (group97 y))

def trial (x y : D) (l r : Bool) := (front x y l r).append sameWord.val.2

def result (x y : D) (l r : Bool) := output (turn l x) (turn r y)

end Seeker.Persistence309
