/-
APF Foundation Ledger — private research, Seeker 192
name: APFSeeker_one_signal_word_undoes_the_ordinary_knock_in_either_order
title: The relative word and a complete knock are mutual inverses at the served phases
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The fixed relative drive list and ordinary four-tick word, applied to the reached low or high phase. Complete agreement retains the other ring, the grid and the listed marks.
statement: Both compositions return the complete B01 class and every spent-prefix admission answer. No erasure of raw syntax or change to the joint protocol is required.
-/
import Theorems.Thm_APFSeeker_relative_inputs_execute_without_inspecting_the_starting_phase
import Theorems.Thm_APFSeeker_an_interrupted_input_reaches_the_predecessor_at_every_start_only_on_E4

set_option autoImplicit false

namespace Seeker.Revive192

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open Seeker.Time185
open APFOne.TurnWriter
open Seeker.Return (cls)
open APFOccupant.OnTheOriginal (Obj profileReading)
open APFMark.Inside (twoModulators Wire)
open APFMark.Wired
open Seeker.Held094 (memory94 setWord94 decode94)
open Seeker.Cells151 (residual readCell)

open Seeker.Origin188 (Gates answer op run turn)
open Seeker.Split150 (feedback)

open APFSib.EightMarks (Net HalfTurn inputAt e4Net valueOf)

open Seeker.Origin188 (probeAt prefixAt result commands inspect)
open Seeker.Source190 (predict ordinary drawing possible Row)

open Seeker.Withdraw191 (pulse respond oppositeStart joined waitLow)
open APFSib.EightMarks (MeetsAll)


open Seeker.Withdraw191 (cutPaid otherCut sameFuture)

theorem sameClass (C : NNReal) (s t : Room) (p : Fin 4)
    (hp : atPhase 0 s p) (hq : atPhase 0 t p)
    (grid : t.1 = s.1) (listed : t.2.1 = s.2.1)
    (other : context89 t.2 1 = context89 s.2 1) :
    cls C t = cls C s := by
  have both : ∀ k, context89 t.2 k = context89 s.2 k := by
    intro k
    fin_cases k
    · exact Eq.trans hq (Eq.symm hp)
    · exact other
  apply Quot.sound
  apply ReturnTest.agree_gives_same_profile
  exact ⟨grid,fun i => congrArg value (congrFun listed i),Profile186.cells _ _ both⟩

theorem previousPhase (s : Room) (p : Fin 4) (hp : atPhase 0 s p) :
    atPhase 0 (previous s) (p+3) := by
  have base : context89 s.2 0 = (xor (input p) false,eight p) := by
    rw [show xor (input p) false = input p by cases input p <;> rfl]
    exact hp
  have e := method s (input p) false (eight p) controls base
  obtain ⟨h,hs,_⟩ := Source190.both.1
  have eq : follow e4Net (eight p) (controls.map (fun b => xor (input p) b)) =
      eight (p+3) := (predecessorLaw e4Net h hs).mpr rfl p
  have a : xor (input p) (side false controls) = input (p+3) := by
    fin_cases p <;> decide +kernel
  unfold scheduleResult at e
  rw [eq,a] at e
  exact e

theorem nextPhase (s : Room) (p : Fin 4) (hp : atPhase 0 s p) :
    atPhase 0 (successor s) (p+1) := by
  have eq : (Seeker.Identify150.switched p,expected p 4) = (input (p+1),eight (p+1)) := by
    fin_cases p <;> decide +kernel
  exact (Trace150.cutReading 0 s p hp 4).trans eq

theorem inverse (C : NNReal) (hr : Respects C) (b : Bool) (w : LocalWord) (s : Room)
    (done : Complete C hr b w s) (lit : ∀ i, value (s.2.1 i) = true)
    (p : Fin 4) (hp : atPhase 0 s p) :
    Complete C hr b (w.append back) (previous s) ∧ atPhase 0 (previous s) (p+3) ∧
    Complete C hr b (w.append forward) (successor s) ∧ atPhase 0 (successor s) (p+1) ∧
    joined C hr b ((w.append back).append forward) w (successor (previous s)) s ∧
    joined C hr b ((w.append forward).append back) w (previous (successor s)) s := by
  obtain ⟨a,l,g,r,o⟩ := paid C hr b w s done lit false controls
  obtain ⟨d,f⟩ := cutPaid C hr b w s 4 done lit
  have prev := previousPhase s p hp
  have next := nextPhase s p hp
  have cost := (cutPaid C hr b _ (previous s) 4 a l).1
  obtain ⟨price,_,g',r',o'⟩ := paid C hr b _ (successor s) d f false controls
  have i := nextPhase (previous s) (p+3) prev
  have j := previousPhase (successor s) (p+1) next
  rw [show p+3+1 = p by omega] at i
  rw [show p+1+3 = p by omega] at j
  refine ⟨a,prev,d,next,sameFuture C hr b _ _ _ _ cost done ?_,
    sameFuture C hr b _ _ _ _ price done ?_⟩
  · exact sameClass C s _ p hp i ((Trace150.cutGrid 0 (previous s) 4).trans g)
      ((Trace150.cutListed 0 (previous s) 4).trans r) ((otherCut (previous s) 4).trans o)
  · exact sameClass C s _ p hp j (g'.trans (Trace150.cutGrid 0 s 4))
      (r'.trans (Trace150.cutListed 0 s 4)) (o'.trans (otherCut s 4))

end Seeker.Revive192
