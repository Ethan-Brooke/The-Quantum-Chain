/-
APF Foundation Ledger — private research, Seeker 259
name: APFSeeker_the_native_reread_after_the_keeper_recovers_only_the_same_positive_entry
title: The same positive reread executes after the complete original word at the original three addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, Source241, Arrival255, Start256 and Gate258.
statement: The same positive reread executes after the complete original word at the original three addresses. Original supplied world. Comparison through the original writer, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_complete_first_writes_have_the_same_entry_and_the_full_spent_union
import Theorems.Thm_APFSeeker_the_reread_statements_for_service_at_two_homes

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

open Seeker.TwoHomes145 (readHome)

theorem fresh (m : Memory) (i : Bool) :
    Gate258.blank (Match128.six (focused m i)) ∧
    ¬ ∃ z, Executes step (readHome site) (Match128.six (focused m i)) z := by
  have b : Gate258.blank (Match128.six (focused m i)) := by
    intro r
    change (atTime i (src m)).1.1 r = false
    cases i <;> rfl
  refine ⟨b,?_⟩
  rintro ⟨_,_,⟨p,_⟩,_⟩
  exact Bool.false_ne_true ((b key).symm.trans p)

theorem oldKey : (Sum.inl key : Rec gTwo) ∈ keys := by
  rw [keys,ServingMotion.original_records,Finset.map_singleton]
  exact Finset.mem_union_left _ (Finset.mem_singleton_self _)

theorem readAt (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    let z := ready (focused m i)
    Executes step (readHome site) (record m i) (record m i) ∧
      Executes step (readHome site) z z := by
  intro z
  have lit := ((exactEntry C hc hr m i).2.1 key).mpr rfl
  exact ⟨TwoHomes145.reread site _ lit,TwoHomes145.reread site z lit⟩

theorem checked (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    let w := ((toRecord m i).append keep).append (readHome site)
    let x := src m
    let y := ready (focused m i)
    InClass C gTwo x ⟨gTwo,w⟩ ∧ history C hr x w y keys 3 := by
  intro w x y
  have h := (afterFirst C hc hr m i).2.2.2.2
  have e : Executes step w x y := (executes_append step _ _ _ _).mpr
    ⟨y,h.1,(readAt C hc hr m i).2⟩
  have c : charge w = keys := by
    rw [show w = ((toRecord m i).append keep).append (readHome site) from rfl,
      charge_append,h.2.2.1,TwoHomes145.singleBill]
    exact Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr oldKey)
  have k := Relative225.price C x y w e keys c 3 Fork240.basic
  exact ⟨k.2.1.mpr (Fork240.capacity C hc),e,h.2.1,c,k⟩

end Seeker.Write259
