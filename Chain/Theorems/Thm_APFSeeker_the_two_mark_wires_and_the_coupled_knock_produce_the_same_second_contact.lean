/-
APF Foundation Ledger — private research, Seeker 261
name: APFSeeker_the_two_mark_wires_and_the_coupled_knock_produce_the_same_second_contact
title: Retain the successful contact, change both inputs and read the other contact in either implementation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, APFMark.Words, CornerScalar, Start256, Gate258 and Feed260.
statement: Retain the successful contact, change both inputs and read the other contact in either implementation. Original supplied world. Native words with their actual reads and spent sets. No scheduler axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_ContactTurnAndTiming261

set_option autoImplicit false

namespace Seeker.Cross261

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Arrival255 (src oneHeading)
open Seeker.Gate258 (mix)
open Seeker.Source241 (written)
open Seeker.Return (cls satisfies)
open Seeker.Write259 (focused)
open APFOne.CornerScalar (state field joint num)
open APFPaper6.TwoWaysGrid (JField)
open APFPaper6.TurnRule3 (Num4)

open Seeker.Feed260 (contactRead settledResponse answers port drives)
open Seeker.Knock132 (afterMem)
open Seeker.Domain089 (context89)

theorem fromFeedback (d e : D) (j : Fin 2) (h : port j (answers d e) = true) :
    let m := canonical97 d e
    Executes step (check j) (src m) (settledResponse m) ∧
    charge (check j) ⊆ keys ∧ (settledResponse m).1 = (src m).1 := by
  intro m
  obtain ⟨p,c,g⟩ := Feed260.sendRun m
  refine ⟨(executes_append step _ _ _ _).mpr
    ⟨_,p,(Feed260.positive d e j _).mpr ⟨h,rfl⟩⟩,?_,g⟩
  rw [check,charge_append]
  exact Finset.union_subset c (Cells151.cost _)

theorem alternatives (s : Room) (b : Bool) :
    Executes step (change b) s (afterChange b s) ∧
    charge (change b) = charge coupled ∧
    afterChange b s = (if b then spin 1 (afterChange false s) else afterChange false s) := by
  have k := the_coupled_step_does_on_the_marks_what_the_knock_of_both_does_and_keeps_the_same_records
    gTwo (0,0) s
  cases b
  · refine ⟨k.1,?_,rfl⟩
    change charge pairWire = keptFrag gTwo _ _ (.knockBoth (0,0)) ∪ ∅
    rw [Finset.union_empty]
    exact k.2.symm
  · exact ⟨⟨_,⟨trivial,rfl⟩,rfl⟩,rfl,rfl⟩

theorem swapped (b : Bool) (s : Room) (k : Fin 2) :
    port k (drives (afterChange b s)) = !(port k (drives s)) := by
  have eq : (afterChange b s).2 = afterMem 0 (afterMem 1 s.2) := by cases b <;> rfl
  unfold drives
  rw [eq,Knock132.contextAction,Knock132.contextAction]
  fin_cases k <;> rfl

theorem secondRead (d e : D) (j : Fin 2) (b : Bool) (h : port j (answers d e) = true) :
    let t := afterChange b (settledResponse (canonical97 d e))
    Executes step (contactRead (1-j)) t t ∧
    ¬ ∃ y, Executes step (contactRead j) t y := by
  intro t
  have off : port (1-j) (answers d e) = false :=
    (show ∀ x y : D, ∀ k : Fin 2, port k (answers x y) = true →
      port (1-k) (answers x y) = false by decide +kernel) d e j h
  have a (k : Fin 2) : Cells151.bit t (Drive197.contact k) = !(port k (answers d e)) := by
    rw [Feed260.probeContact]
    unfold t
    rw [swapped,(Feed260.drivenPair d e).2]
  constructor
  · exact (Cells151.readIff _ _ _).mpr ⟨by rw [a,off]; rfl,rfl⟩
  · rintro ⟨y,x⟩
    have yes := ((Cells151.readIff _ t y).mp x).1
    rw [a,h] at yes
    exact Bool.false_ne_true yes

end Seeker.Cross261
