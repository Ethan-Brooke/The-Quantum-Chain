/-
APF Foundation Ledger — private research, Seeker 259
name: APFSeeker_both_complete_first_writes_have_the_same_entry_and_the_full_spent_union
title: The first grid write executes at the original key with its full prefix charge before the keeper
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, Source241, Arrival255, Start256 and Gate258.
statement: The first grid write executes at the original key with its full prefix charge before the keeper. Original supplied world. Comparison through the original writer, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_actual_focused_room_serves_and_writes_the_calculated_field
import Theorems.Thm_APFSeeker_the_first_pair_write_has_already_spent_exactly_the_three_original_keys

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

theorem firstRun (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    Executes step (toRecord m i) (src m) (record m i) := by
  rw [toRecord,Word.append_assoc,Word.append_assoc,splitAfter (resetReached m i)]
  rw [splitAfter (FieldLap130.run false (cleared m i))]
  change Executes step (Coupling.motion.append make) (focused m i) (record m i)
  rw [splitAfter (Run128.sixRun (focused m i))]
  exact ⟨_,(exactEntry C hc hr m i).1,rfl⟩

theorem paidFirst (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    let w := toRecord m i
    let x := src m
    let y := record m i
    Executes step w x y ∧ InClass C gTwo x ⟨gTwo,w⟩ ∧
    charge w = keys ∧ (∀ ε, Price086.bill86 ε w = 3 * ε) ∧
    ∀ {g : Ctx} (u : Word Fr gTwo g), InClass C gTwo x ⟨g,w.append u⟩ ↔
      (∃ z, Executes step u y z) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  intro w x y
  have r := firstRun C hc hr m i
  have c := price C hc hr m i
  obtain ⟨a,b,d⟩ := Relative225.price C x y w r keys c 3 Fork240.basic
  exact ⟨r,b.mpr (Fork240.capacity C hc),c,a,d⟩

theorem afterFirst (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    let a := focused m i
    let w := (toRecord m i).append keep
    let x := src m
    receipt C hr m i w ∧ reaches C hr a ∧ Executes step keep (record m i) (ready a) ∧
    InClass C gTwo x ⟨gTwo,w⟩ ∧ history C hr x w (ready a) keys 3 := by
  intro a w x
  have r : receipt C hr m i w := by
    rw [show w = (lead m i).append resume from whole m i]
    exact (Gate258.serviceAt C hc hr m i).2.2.2.1
  refine ⟨r,?_⟩
  obtain ⟨_,_,_,_,_,_,b,f,q,u,h⟩ := r
  have eq : b = a := (Origin248.endOf _ f).symm.trans (Origin248.endOf _ (throughFocus m i))
  subst b
  exact ⟨q,(splitAfter (firstRun C hc hr m i) keep _).mp h.1,u,h⟩

end Seeker.Write259
