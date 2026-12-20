/-
APF Foundation Ledger — private research, Seeker 259
name: APFSeeker_the_first_pair_write_has_already_spent_exactly_the_three_original_keys
title: By the first write both mark addresses and the one grid address are already in the union
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, Source241, Arrival255, Start256 and Gate258.
statement: By the first write both mark addresses and the one grid address are already in the union. Original supplied world. Comparison through the original writer, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_FirstRecord259

set_option autoImplicit false

namespace Seeker.Write259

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
open Seeker.Read246
open Seeker.Timing247 (onset captured observe tag enter)
open Seeker.Contact249
open Seeker.Origin248 (entrance earlierSign)
open Seeker.Ancestry250 (cutAt high)
open Seeker.Arrival255
open Seeker.Start256
open Seeker.Gate258 (lead arrive agrees)
open Seeker.Source241 (initial written)
open Seeker.Raw243 (reset resetRun)
open Seeker.Pair083 (named83)
open Seeker.Ancestry250 (gainFor)
open Seeker.Derivation (flatWrite)
open APFPaper6.TwoWays (Joint2)
open Seeker.RingTest (J)

theorem whole (m : Memory) (i : Bool) :
    (toRecord m i).append keep = (lead m i).append resume := by
  have e : make.append keep = TurnWriter.writeServe site := rfl
  rw [toRecord,Word.append_assoc,e]
  simp only [toReset,resume,closeWord,Coupling.trial,Word.append_assoc]

theorem included (m : Memory) (i : Bool) :
    charge remaining ⊆ charge (toRecord m i) := by
  rw [toRecord,toReset,charge_append,charge_append,charge_append,charge_append,charge_append]
  intro k hk
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _ hk))))

theorem bothMarks (j : Fin 2) : inrE gTwo j ∈ charge remaining := by
  rw [remaining,choose,charge_append,charge_append,charge_append,charge_append,
    Knock132.nativeCharge,Knock132.nativeCharge]
  fin_cases j
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))))

theorem singleKey : charge make = {inlE gTwo key} := by
  change keptFrag gTwo gTwo gTwo (TurnWriter.writer site) ∪ ∅ = _
  rw [Finset.union_empty]
  exact Finset.map_singleton _ _

theorem cover (s : Finset (Rec gTwo)) (p : inlE gTwo key ∈ s)
    (q : ∀ j : Fin 2, inrE gTwo j ∈ s) : keys ⊆ s := by
  rw [keys,ServingMotion.original_records,Finset.map_singleton]
  refine Finset.union_subset (Finset.singleton_subset_iff.mpr p) ?_
  intro k hk
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hk
  exact q j

theorem allPaid (m : Memory) (i : Bool) : keys ⊆ charge (toRecord m i) := by
  refine cover _ ?_ (fun j => included m i (bothMarks j))
  rw [toRecord,charge_append,singleKey]
  exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

theorem price (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    charge (toRecord m i) = keys := by
  have r := (Gate258.serviceAt C hc hr m i).2.2.2.1
  obtain ⟨_,_,_,_,_,_,a,_,_,_,hist⟩ := r
  have h : charge ((lead m i).append resume) = keys := hist.2.2.1
  rw [← whole,charge_append] at h
  apply Finset.Subset.antisymm _ (allPaid m i)
  rw [← h]
  exact Finset.subset_union_left

end Seeker.Write259
