/-
APF Foundation Ledger — private research, Seeker 197
name: APFSeeker_the_three_heading_patterns_have_distinct_paid_effects
title: The same offered response visits all three weight patterns in succession after one fixed preparation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 196, the original ring tick, the two-bank reading, Paper 6 SideOpen and Sib Part 10.
statement: The same offered response visits all three weight patterns in succession after one fixed preparation. Original supplied receiver and chosen mark wiring only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_receiver_uses_the_relay_at_three_keys

set_option autoImplicit false

namespace Seeker.Drive197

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

theorem matchRings (s : Room) (k : Fin 2) :
    context89 (pairedStart s).2 k = context89 s.2 0 := by
  apply Prod.ext
  · fin_cases k <;> rfl
  · funext i
    fin_cases k <;> fin_cases i <;> rfl

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem prepare (h : served C hr b w s a) :
    served C hr b (samePhase w) (pairedStart s) (a.1,a.1) :=
  ⟨Relay196.sendPaid h.1 h.2.1 duplicate, h.2.1,
   (matchRings s 0).trans h.2.2.1,(matchRings s 1).trans h.2.2.1⟩

theorem chain (h : served C hr b w s a) (n : ℕ) :
    served C hr b (repeatWord w n) (endRoom^[n] s) (cycle^[n] a) ∧
    (endRoom^[n] s).1 = s.1 ∧ (endRoom^[n] s).2.1 = s.2.1 := by
  induction n with
  | zero => exact ⟨h,rfl,rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' cycle]
    obtain ⟨_,run,grid,listed,_⟩ := witness ih.1
    exact ⟨run,grid.trans ih.2.1,listed.trans ih.2.2⟩

theorem actualMass (h : served C hr b w s a) :
    measured s = weights (relay (vector a)) := by
  rw [measured,(Relay196.relayFamily h).2.1,Frame194.readAt s a h.2.2]

theorem pattern (p : Fin 4) :
    let a : Pair := (p,p)
    weights (relay (vector a)) = (4,4) ∧
    weights (relay (vector (cycle a))) = (0,8) ∧
    weights (relay (vector (cycle (cycle a)))) = (8,0) ∧
    cycle a = (p+1,p+2) ∧ cycle (cycle a) = (p+1,p) ∧
    cycle (cycle (cycle a)) = (p+2,p+1) := by
  fin_cases p <;> decide +kernel

theorem three (h : served C hr b w s a) :
    let r := pairedStart s
    let v := samePhase w
    let p := a.1
    served C hr b v r (p,p) ∧
    measured r = (4,4) ∧
    served C hr b (v.append lap) (endRoom r) (p+1,p+2) ∧
    measured (endRoom r) = (0,8) ∧
    served C hr b ((v.append lap).append lap) (endRoom (endRoom r)) (p+1,p) ∧
    measured (endRoom (endRoom r)) = (8,0) ∧
    served C hr b (((v.append lap).append lap).append lap)
      (endRoom (endRoom (endRoom r))) (p+2,p+1) := by
  have h0 := prepare h
  have h1 := law h0
  have h2 := law h1
  have h3 := law h2
  obtain ⟨m0,m1,m2,p1,p2,p3⟩ := pattern a.1
  exact ⟨h0,(actualMass h0).trans m0,p1 ▸ h1,(actualMass h1).trans m1,
    p2 ▸ h2,(actualMass h2).trans m2,p3 ▸ h3⟩

end Seeker.Drive197
