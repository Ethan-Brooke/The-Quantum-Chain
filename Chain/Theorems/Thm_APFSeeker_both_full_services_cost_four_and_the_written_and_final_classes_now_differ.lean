/-
APF Foundation Ledger — private research, Seeker 271
name: APFSeeker_both_full_services_cost_four_and_the_written_and_final_classes_now_differ
title: The two full services retain identical books and marks with distinct written and final classes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Home263, Raw267, Remainder269 and Persistence270.
statement: The two full services retain identical books and marks with distinct written and final classes. Supplied original world, source and schedules.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_actual_contacts_run_and_deliver_the_computed_slice_to_the_original_service
import Theorems.Thm_APFSeeker_the_fourth_key_and_the_forward_pair_key_are_fresh_and_distinct

set_option autoImplicit false

namespace Seeker.Witness271

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open Seeker.Raw267 (here reference rows)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Home263 (sectionAt toStart)
open Seeker.Fork240 (pos seed extra joined hit echo probe endRoom)
open Seeker.Write259 (make)
open Seeker.Past245 (W)

open Seeker.Source241 (query queryRun sameAt exactBook)
open Seeker.Fork240 (both)

theorem fourService (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (e : Bool) :
    let x := atGate m e
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    InClass C gTwo x sameWord.val ∧ history C hr x Coupling.trial (ready x) keys 3 ∧
    step gTwo gTwo (TurnWriter.writer site) (six x) (written x) ∧
    history C hr (src m) (service m e) (ready x) four 4 := by
  intro x
  obtain ⟨j,k,l,_⟩ := Remainder269.boundary C hc hr m e
  obtain ⟨p,q,r,_⟩ := serves C hc hr m e
  have t : Executes step (service m e) (src m) (ready x) :=
    (executes_append step _ _ _ _).mpr ⟨_,(physical m e).2.2.2.2.2,q.1⟩
  have b := (routePrice C hc hr m e).1
  exact ⟨j,k,l,p,q,r,t,q.2.1,b,Relative225.price C _ _ _ t four b 4 amounts.1⟩

theorem book (m : Memory) (e : Bool) (k : TiedGrid.Rc) :
    (written (atGate m e)).1.1 k = true ↔ k = Write259.key ∨ k = slot := by
  change Function.update (Function.update (start m true e).1.1 slot true)
    Write259.key true k = true ↔ _
  by_cases a : k = Write259.key
  · simp [a]
  by_cases b : k = slot
  · rw [Function.update_of_ne a,b,Function.update_self]
    simp
  rw [Function.update_of_ne a,Function.update_of_ne b,Home263.clean m true e k a]
  simp [a,b]

theorem sameKept (m : Memory) :
    let x := atGate m false
    let y := atGate m true
    (written x).1.1 = (written y).1.1 ∧ (written x).2 = (written y).2 ∧
    (ready x).1.1 = (ready y).1.1 ∧ (ready x).2 = (ready y).2 := by
  intro x y
  have books : (written x).1.1 = (written y).1.1 := by
    funext k
    exact Bool.eq_iff_iff.mpr ((book m false k).trans (book m true k).symm)
  have mem (i : Bool) : (atGate m i).2 = Pair083.named83 := by
    change (start m true i).2 = _
    cases i <;> rfl
  have mw (s : Room) : (written s).2 = s.2 := rfl
  refine ⟨books,(mw x).trans (((mem false).trans (mem true).symm).trans (mw y).symm),books,?_⟩
  rw [Order264.postMarks,Order264.postMarks]
  exact congrArg _ ((mem false).trans (mem true).symm)

theorem changedCarrier (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (e : Bool) :
    cls C (written (atGate m e)) ≠ (alignTwo C hr site).carrier := by
  intro old
  exact (by decide : slot ≠ TiedGrid.pairRec (0,0) site false)
    ((exactBook C hc hr old slot).mp ((book m e slot).mpr (Or.inr rfl)))

theorem sense (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (e : Bool) :
    let x := atGate m e
    (InClass C gTwo (written x) ⟨both,query⟩ ↔ e = false) ∧
    (InClass C gTwo (ready x) ⟨both,query⟩ ↔ e = false) := by
  intro x
  obtain ⟨_,_,_,u,v⟩ := serves C hc hr m e
  have fit : calibration gTwo (charge query) ≤ cap C gTwo := by
    rw [Source241.queryCost]
    exact le_trans (by simp [calibration]) (Fork240.capacity C hc)
  exact ⟨(and_iff_left fit).trans ((queryRun _).trans (signal _ _ _ u)),
    (and_iff_left fit).trans ((queryRun _).trans (signal _ _ _ v))⟩

theorem survives (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    let x := atGate m false
    let y := atGate m true
    cls C (written x) ≠ cls C (written y) ∧ cls C (ready x) ≠ cls C (ready y) := by
  intro x y
  obtain ⟨a,b⟩ := sense C hc hr m false
  obtain ⟨c,d⟩ := sense C hc hr m true
  exact ⟨fun h => (by decide : true ≠ false) (c.mp ((sameAt C h query).mp (a.mpr rfl))),
    fun h => (by decide : true ≠ false) (d.mp ((sameAt C h query).mp (b.mpr rfl)))⟩

end Seeker.Witness271
