/-
APF Foundation Ledger — private research, Seeker 193
name: APFSeeker_reflecting_the_served_ring_at_both_ends_reverses_every_finite_number_of_knocks
title: The reversal of any finite string of original knocks by reflecting the held phase at both ends
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 190 and 192 on the original served ring. Sib 490 motivated the question. No grid walk or space transformation is identified with this operation.
statement: For all four starts and either launch, the two histories reach one B01 class with the same task and admission for each future including the full spent union. No spatial grid operation is assumed.
-/
import Theorems.Thm_APFSeeker_one_input_schedule_reflects_the_held_cycle_and_another_drawing_can_reflect_it_differently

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

theorem conjugate (p : Fin 4) (n : ℕ) :
    1 - shift false (1-p) n = shift true p n := by
  induction n with
  | zero => exact (show ∀ a : Fin 4, 1-(1-a) = a by decide +kernel) p
  | succ n ih =>
    have step : ∀ a : Fin 4, 1-(a+1) = (1-a)+3 := by decide +kernel
    rw [shift,shift]
    change 1 - (shift false (1-p) n + 1) = shift true p n + 3
    rw [step,ih]

theorem paidStep (C : NNReal) (hr : Respects C) (b : Bool)
    (w : LocalWord) (s : Room) (done : Complete C hr b w s)
    (lit : ∀ i, value (s.2.1 i) = true)
    (p : Fin 4) (hp : atPhase 0 s p) (rev : Bool) :
    let z := moveRoom rev s
    Complete C hr b (w.append (moveWord rev)) z ∧
    atPhase 0 z (p + (if rev then 3 else 1)) ∧
    (∀ i, value (z.2.1 i) = true) ∧ z.1 = s.1 ∧ z.2.1 = s.2.1 ∧
    context89 z.2 1 = context89 s.2 1 := by
  cases rev with
  | false =>
    obtain ⟨c,t⟩ := cutPaid C hr b w s 4 done lit
    exact ⟨c,nextPhase s p hp,t,Trace150.cutGrid 0 s 4,Trace150.cutListed 0 s 4,otherCut s 4⟩
  | true =>
    simp only [moveRoom,moveWord,if_true,previous,back]
    obtain ⟨c,t,g,r,o⟩ := paid C hr b w s done lit false controls
    exact ⟨c,previousPhase s p hp,t,g,r,o⟩

theorem runMany (C : NNReal) (hr : Respects C) (b : Bool)
    (w : LocalWord) (s : Room) (done : Complete C hr b w s)
    (lit : ∀ i, value (s.2.1 i) = true)
    (p : Fin 4) (hp : atPhase 0 s p) (rev : Bool) (n : ℕ) :
    let y := repeatRoom rev s n
    Complete C hr b (repeatWord rev w n) y ∧ atPhase 0 y (shift rev p n) ∧
      (∀ i, value (y.2.1 i) = true) ∧
      y.1 = s.1 ∧ y.2.1 = s.2.1 ∧ context89 y.2 1 = context89 s.2 1 := by
  induction n with
  | zero => exact ⟨done,hp,lit,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,d,l,g,r,o⟩ := ih
    obtain ⟨c,e,t,g',r',o'⟩ := paidStep C hr b _ _ a l _ d rev
    rw [repeatWord,repeatRoom,shift]
    exact ⟨c,e,t,g'.trans g,r'.trans r,o'.trans o⟩

theorem bothEnds (C : NNReal) (hr : Respects C) (b : Bool)
    (w : LocalWord) (s : Room) (done : Complete C hr b w s)
    (lit : ∀ i, value (s.2.1 i) = true)
    (p : Fin 4) (hp : atPhase 0 s p) (n : ℕ) :
    let y := repeatRoom false (flipRoom s) n
    let v := repeatWord false (w.append flipWord) n
    let z := repeatRoom true s n
    Complete C hr b (w.append flipWord) (flipRoom s) ∧
    atPhase 0 (flipRoom s) (1-p) ∧
    Complete C hr b v y ∧ atPhase 0 y (shift false (1-p) n) ∧
    atPhase 0 (flipRoom y) (shift true p n) ∧ atPhase 0 z (shift true p n) ∧
    joined C hr b (v.append flipWord) (repeatWord true w n) (flipRoom y) z := by
  obtain ⟨c,l,g,r,o⟩ := paid C hr b w s done lit false flipLevels
  have f := flipPhase s p hp
  obtain ⟨d,t,j,g',r',o'⟩ := runMany C hr b _ _ c l _ f false n
  obtain ⟨a,_,g'',r'',o''⟩ := paid C hr b _ _ d j false flipLevels
  have finish := flipPhase _ _ t
  rw [conjugate] at finish
  obtain ⟨backward,q,_,i,u,k⟩ := runMany C hr b w s done lit p hp true n
  refine ⟨c,f,d,t,finish,q,sameFuture C hr b _ _ _ _ a backward ?_⟩
  exact sameClass C _ _ _ q finish
    (g''.trans (g'.trans (g.trans i.symm)))
    (r''.trans (r'.trans (r.trans u.symm)))
    (o''.trans (o'.trans (o.trans k.symm)))

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ m : Fin 4, ∀ b : Bool,
      let s := reached 0 m.val home
      let w := startLeg 0 m.val
      HeldGrid138.OriginalRun C hr b 0 ∧ Complete C hr b w s ∧ atPhase 0 s 0 ∧
      ∀ p : Fin 4,
        let x := reached 0 p.val s
        let a := w.append (knocks 0 p.val)
        Complete C hr b a x ∧ atPhase 0 x p ∧
        Complete C hr b (a.append flipWord) (flipRoom x) ∧ atPhase 0 (flipRoom x) (1-p) ∧
        ∀ n : ℕ,
          let y := repeatRoom false (flipRoom x) n
          let v := repeatWord false (a.append flipWord) n
          let z := repeatRoom true x n
          Complete C hr b v y ∧ atPhase 0 y (shift false (1-p) n) ∧
          atPhase 0 (flipRoom y) (shift true p n) ∧ atPhase 0 z (shift true p n) ∧
          joined C hr b (v.append flipWord) (repeatWord true a n) (flipRoom y) z := by
  obtain ⟨m,ok⟩ := Profile186.named C hc hr 0
  refine ⟨m,?_⟩
  intro b
  obtain ⟨base,_,cost,start,_,all⟩ := ok b
  refine ⟨base,cost,start.1,?_⟩
  intro p
  let s := reached 0 m.val home
  let x := reached 0 p.val s
  obtain ⟨phase,done,_⟩ := all p
  have light : ∀ i, value (x.2.1 i) = true := by
    have same : x.2.1 = s.2.1 := Prepare150.own 0 p.val s
    rw [same]
    exact drawn 0 m.val
  have f := bothEnds C hr b _ x done light p phase
  exact ⟨done,phase,(f 0).1,(f 0).2.1,fun n => (f n).2.2⟩

end Seeker.Reflection193
