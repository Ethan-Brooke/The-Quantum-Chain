/-
APF Foundation Ledger — private research, Seeker 261
name: APFSeeker_both_contacts_can_be_read_on_the_same_trial_before_either_start_time
title: Both contacts can be read on one trial before either clock offer with the original service and whole bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, APFMark.Words, CornerScalar, Start256, Gate258 and Feed260.
statement: Both contacts can be read on one trial before either clock offer with the original service and whole bill. Original supplied world. Native words with their actual reads and spent sets. No scheduler axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_all_successful_three_key_preparations_can_exchange_their_two_native_paths
import Theorems.Thm_APFSeeker_the_two_mark_wires_and_the_coupled_knock_produce_the_same_second_contact
import Theorems.Thm_APFSeeker_the_original_writer_and_keeper_run_after_either_timing_and_either_knock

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

open Seeker.Feed260 (settledResponse contactRead answers port)

theorem atGate (d e : D) (j : Fin 2) (h : port j (answers d e) = true) (b : Bool) :
    let m := canonical97 d e
    Executes step ((check j).append (change b)) (src m) (afterChange b (settledResponse m)) ∧
    charge ((check j).append (change b)) ⊆ keys := by
  intro m
  obtain ⟨a,c,_⟩ := fromFeedback d e j h
  obtain ⟨g,k,_⟩ := alternatives (settledResponse m) b
  refine ⟨(executes_append step _ _ _ _).mpr ⟨_,a,g⟩,?_⟩
  rw [charge_append,k]
  exact Finset.union_subset c spinCost

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (d e : D) (j : Fin 2) (h : port j (answers d e) = true) (b i : Bool) :
    let m := canonical97 d e
    let head := (check j).append (change b)
    complete C hr (src m) (startPath j b i) (launch m b i) ∧
    complete C hr (src m) ((head.append (contactRead (1-j))).append (lastFlight i)) (launch m b i) := by
  intro m head
  obtain ⟨g,k⟩ := atGate d e j h b
  obtain ⟨t,y⟩ := transport m (settledResponse m) (fromFeedback d e j h).2.2 b i
  have v := (secondRead d e j b h).1
  have r := service C hc hr m b i
  constructor
  · apply finishRun C hc hr
    refine ⟨(executes_append step _ _ _ _).mpr ⟨_,g,t⟩,?_,r⟩
    rw [startPath,charge_append]
    exact Finset.union_subset k y
  · apply finishRun C hc hr
    have p : Executes step (head.append (contactRead (1-j))) (src m)
        (afterChange b (settledResponse m)) :=
      (executes_append step _ _ _ _).mpr ⟨_,g,v⟩
    refine ⟨(executes_append step _ _ _ _).mpr ⟨_,p,t⟩,?_,r⟩
    rw [charge_append,charge_append]
    exact Finset.union_subset (Finset.union_subset k (Cells151.cost (Drive197.contact (1-j)))) y

theorem bothTimes (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (d e : D) :
    let m := canonical97 d e
    ∃ j : Fin 2, port j (answers d e) = true ∧ ∀ b : Bool,
      let t := afterChange b (settledResponse m)
      let head := (check j).append (change b)
      (¬ ∃ y, Executes step (contactRead j) t y) ∧
      ∀ i : Bool, complete C hr (src m)
        ((head.append (contactRead (1-j))).append (lastFlight i)) (launch m b i) := by
  intro m
  obtain ⟨j,yes,_⟩ := Feed260.oneContact C hc hr d e
  have h := (Feed260.exactGuard C hc hr d e j true).mp (yes true).1
  exact ⟨j,h,fun b => ⟨(secondRead d e j b h).2,fun i => (named C hc hr d e j h b i).2⟩⟩

end Seeker.Cross261
