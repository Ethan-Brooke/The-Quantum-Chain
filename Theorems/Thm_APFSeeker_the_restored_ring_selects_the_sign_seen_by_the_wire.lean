/-
APF Foundation Ledger — private research, Seeker 223
name: APFSeeker_the_restored_ring_selects_the_sign_seen_by_the_wire
title: The compensation determines the sign at a fixed paid test
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, 146 registration, 222 sign test, TwoG and JointSheets.
statement: The compensation determines the sign at a fixed paid test. The compensation is a chosen word.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoRegisteredHomesAndAChosenCompensatedTurn

set_option autoImplicit false

namespace Seeker.Homes223

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFMark.Inside (twoModulators sideAt)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (pairF JField)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (whereAt endpoint spent)
open Seeker.Knock132 (afterMem nativeWord after)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFSib.JointSheets

open Seeker.Sheet222 (joint ref)
open Seeker.Held094 (memory94)

theorem baseContext (k : Fin 2) : context89 (memory94 base base) k = base := by
  have d := Held094.decode94 base base
  fin_cases k
  · exact d.1
  · exact d.2

theorem baseHeld (k : Fin 2) : held (context89 (memory94 base base) k) := by
  rw [baseContext]
  unfold held
  funext i
  fin_cases i <;> rfl

theorem baseJoint : joint (memory94 base base) = pairM ⟨1,1⟩ ⟨1,1⟩ := by
  rw [joint,Sheet222.parts,Sheet222.parts,baseContext,baseContext]
  rfl

theorem cells (k : Fin 2) (m : Memory) : (afterMem k m).1 = m.1 := by
  have eq := APFSib.OriginalReEntry.each_knock_keeps_the_own_cells m
  fin_cases k
  · exact eq.1
  · exact eq.2

theorem retained (tag : Bool) (m : Memory) :
    (retag tag m).1 = m.1 := by
  simp only [retag,both,cells]

theorem compensation (tag : Bool) (m : Memory) (h : ∀ j, held (context89 m j)) :
    (∀ j, held (context89 (retag tag m) j)) ∧
    joint (retag tag m) = (if tag then knockFirst else knockSecond) (joint m) := by
  let k := spectator tag
  have h1 := Knock132.heldAfter 1 m h
  have h2 := Knock132.heldAfter 0 _ h1
  have h3 := Knock132.heldAfter k _ h2
  have h4 := Knock132.heldAfter k _ h3
  refine ⟨Knock132.heldAfter k _ h4,?_⟩
  let f := if tag then knockSecond else knockFirst
  have once (s : Memory) (hs : ∀ j, held (context89 s j)) :
      joint (afterMem k s) = f (joint s) := by
    dsimp [k,f,spectator]
    split
    · exact (Sheet222.pairAction s hs).2
    · exact (Sheet222.pairAction s hs).1
  have reduce (z : JointM) : f (f (f (knockFirst (knockSecond z)))) =
      (if tag then knockFirst else knockSecond) z := by
    dsimp [f]
    cases tag <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [knockFirst,knockSecond]
  change joint (afterMem k (afterMem k (afterMem k (afterMem 0 (afterMem 1 m))))) = _
  rw [once _ h4,once _ h3,once _ h2,(Sheet222.pairAction _ h1).1,
    (Sheet222.pairAction _ h).2,reduce]

theorem markScore (tag : Bool) (s : Room) :
    scoreJM (joint (turned tag (ready s)).2) ref = if tag then 2 else -2 := by
  change scoreJM (joint (retag tag (memory94 base base))) ref = _
  rw [(compensation tag _ baseHeld).2,baseJoint]
  cases tag <;> decide

end Seeker.Homes223
