/-
APF Foundation Ledger — private research, Seeker 308
name: APFSeeker_TwoWaysToKeepAJointReadingOnTheOriginalReceiver
title: The joint reading and a choice to retain its axis
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097.
statement: The joint reading and a choice to retain its axis. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_097_certificate_at_the_physical_representative_with_the_original_alignment_service_and_whole_three_key_bill

set_option autoImplicit false

namespace Seeker.Persistence308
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

def a : D := (false,false)
def b : D := (true,false)
def c : D := (true,true)
def d : D := (false,true)

/-- The question for any response, including the entire paid domain. -/
def descends {α : Type} (F : D → D → α) : Prop :=
  ∀ x y u v, joint97 x y = joint97 u v → F x y = F u v

/-- A concrete test for loss. In every fiber there is a second presentation
without even one member in the direction of any original member. -/
def companions {α : Type} (F : D → D → α) : Prop :=
  ∀ x y, ∃ u v, F x y = F u v ∧
    ∀ r ∈ numbers (family97 x y), ∀ t ∈ numbers (family97 u v),
      ∀ k : GaussianInt, k • r ≠ t

/-- With the first coordinate cancelled, both members can be negated
together and still belong to this preparation family. -/
def opposite {α : Type} (F : D → D → α) : Prop :=
  ∀ x y, group97 x = false → F x y = F (rev x) (rev y)

def code (x y : D) : Bool × Bool × Bool :=
  if group97 x then bits97 x y else (false,group97 y,false)

def memory (x y : D) : Memory := raw97 (code x y)

def axisWire : Wire twoModulators.dims :=
  (fun _ => .blank, fun j => if j = 13 then .var 11 else .blank)

def branch (want : Bool) : LocalWord :=
  if want then branch97 true else
    .cons (wire97 (guardWire97 false)) (.cons readGuard97 (Word.single (wire97 axisWire)))

def prepare (x y : D) : LocalWord :=
  (setWord94 (state x) (state y)).append (branch (group97 x))

def history (x y : D) : LocalWord := (prepare x y).append sameWord.val.2

def paidFuture (C : NNReal) (s : Room) (w : LocalWord) : (k : Ctx) → Word Fr gTwo k → Prop :=
  fun k q => InClass C gTwo s ⟨k,w.append q⟩

end Seeker.Persistence308
