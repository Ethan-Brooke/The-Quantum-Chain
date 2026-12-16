/-
APF Foundation Ledger — private research, Seeker 201
name: APFSeeker_two_executed_preparations_give_the_same_midpoint_with_different_relay_members
title: Two different splits have exactly the same joint value at the midpoint of the original serving sites
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 138, the original grid, opposed-pair writer and native clock.
statement: Two different splits have exactly the same joint value at the midpoint of the original serving sites. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheSecondPreparationForTheSameMidpointAndItsReading
import Theorems.Thm_APFSeeker_exactly_the_matching_filter_read_finishes_the_same_lap_for_the_same_six_keys

set_option autoImplicit false

namespace Seeker.Flanks201

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (gainPair madePairF)
open Seeker.Clock200

open APFSib.Undoing (famSum)

theorem runFifth (x : Room) (e : x.1.2 = prepared) :
    Executes step fifthWay x (updated x fifthKey extraField) := by
  let v : St atTwo := ((x.1.1,move 5 prepared),x.2)
  have pre : Executes step firstFive x v := by
    have z : Executes step firstFive x ((x.1.1,move 5 x.1.2),x.2) :=
      ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
        _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
    rw [e] at z
    exact z
  have g : TwoWays.secondOpen false (move 5 prepared hub fifthPlace) := by
    unfold TwoWays.secondOpen
    left
    exact Or.inl (by decide +kernel)
  have h : runs (.grid _ (.mk (0,2) false fifthPlace false)) v := ⟨hub,g⟩
  exact (executes_append step firstFive _ _ _).mpr ⟨v,pre,_,⟨h,rfl⟩,_,⟨trivial,rfl⟩,
    _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem fifthRows :
    extraField hub site = (⟨0,-16,-16,0⟩,⟨0,0,0,0⟩) ∧
    extraField hub north = (⟨16,0,0,16⟩,⟨0,0,0,0⟩) := by
  decide +kernel

theorem fifthMiddle : sameMid.1.2 hub middle = (joined true true).1.2 hub middle := by
  change (APFSib.Links.trueFrom (MarkWorld.relay (extraField hub site).1)
      (MarkWorld.relay (extraField hub north).1),
    APFSib.Links.trueFrom (MarkWorld.relay (extraField hub site).2)
      (MarkWorld.relay (extraField hub north).2)) = _
  rw [fifthRows.1,fifthRows.2,joins]
  rfl

theorem collision :
    members extraField = (⟨0,-16,16,0⟩,⟨0,-16,16,0⟩) ∧
    members (offered true true) = (⟨0,0,0,0⟩,⟨0,-32,32,0⟩) ∧
    (sameMid.1.2 hub middle).1 = famSum [(members extraField).1,(members extraField).2] ∧
    ((joined true true).1.2 hub middle).1 =
      famSum [(members (offered true true)).1,(members (offered true true)).2] ∧
    members extraField ≠ members (offered true true) := by
  unfold members
  rw [fifthMiddle,joins,fifthRows.1,fifthRows.2,(values true true).1,(values true true).2]
  decide +kernel

theorem noMiddle (f : Joint2 → Num4 × Num4) :
    ¬ (f (sameMid.1.2 hub middle) = members extraField ∧
       f ((joined true true).1.2 hub middle) = members (offered true true)) := by
  rw [fifthMiddle]
  exact fun ⟨u,v⟩ => collision.2.2.2.2 (u.symm.trans v)

theorem notSameField : sameMid.1.2 ≠ (joined true true).1.2 := by
  intro e
  have h : tickSecond 1 extraField = tickSecond 1 (offered true true) := e
  have q := wholeTick 1 h
  exact collision.2.2.2.2 (congrArg members q)

end Seeker.Flanks201
