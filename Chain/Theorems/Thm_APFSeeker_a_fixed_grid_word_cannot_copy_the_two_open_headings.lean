/-
APF Foundation Ledger — private research, Seeker 197
name: APFSeeker_a_fixed_grid_word_cannot_copy_the_two_open_headings
title: The different heading answers on successive reached displays cannot be copied by a common executed grid word
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 196, the original ring tick, the two-bank reading, Paper 6 SideOpen and Sib Part 10.
statement: The different heading answers on successive reached displays cannot be copied by a common executed grid word. Original supplied receiver and chosen mark wiring only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_three_heading_patterns_have_distinct_paid_effects
import Theorems.Thm_APFSeeker_the_word_grid_statements_for_held_ring_and_original_service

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

theorem openCases (p : Fin 4) :
    let a : Pair := (p,p)
    let u := relay (vector (cycle a))
    let v := relay (vector (cycle (cycle a)))
    lit true u = false ∧ lit false u = true ∧ lit true v = true ∧ lit false v = false := by
  fin_cases p <;> decide +kernel

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem bankGrid (x : Room) : (bank x).1 = x.1 := Knock132.gridFixed 1 x

theorem besideGrid (h : served C hr b w s a) : (bank s).1 = (bank (endRoom s)).1 :=
  (bankGrid s).trans ((witness h).2.2.1.symm.trans (bankGrid (endRoom s)).symm)

theorem view (h : served C hr b w s a) :
    famSum (members (bank s)) = relay (vector a) :=
  (Relay196.relayFamily h).2.1.trans (congrArg relay (Frame194.readAt s a h.2.2))

theorem realCuts (h : served C hr b w s a) :
    let r := pairedStart s
    let v := samePhase w
    let x := endRoom r
    let y := endRoom x
    Complete C hr b ((v.append lap).append present) (bank x) ∧
    Complete C hr b (((v.append lap).append lap).append present) (bank y) ∧
    secondOnly x ∧ firstOnly y ∧
    (bank x).1 = (bank y).1 ∧
    ∀ {g : Ctx} (u : Word Fr gTwo g) {l r' : St g},
      Executes step u (bank x) l → Executes step u (bank y) r' → l.1 = r'.1 := by
  have h1 := law (prepare h)
  have h2 := law h1
  have grid : (bank (endRoom (pairedStart s))).1 =
      (bank (endRoom (endRoom (pairedStart s)))).1 := besideGrid h1
  obtain ⟨u,v,x,y⟩ := openCases a.1
  refine ⟨(Relay196.presentPaid h1).2,(Relay196.presentPaid h2).2,?_,?_,grid,
    fun {_} word {_ _} e f => WordGrid138.sameGrid word grid e f⟩
  · rw [secondOnly,view h1,
      ← litIff,← litIff,u,v]
    exact ⟨by decide,rfl⟩
  · rw [firstOnly,view h2,
      ← litIff,← litIff,x,y]
    exact ⟨rfl,by decide⟩

end Seeker.Drive197
