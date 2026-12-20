/-
APF Foundation Ledger — private research, Seeker 271
name: APFSeeker_the_same_make_moved_across_the_fixed_filter_and_service_changes_the_available_future
title: With identical address and occurrence totals the same home make moved past service changes the next test
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Home263, Raw267, Remainder269 and Persistence270.
statement: With identical address and occurrence totals the same home make moved past service changes the next test. Supplied original world, source and schedules.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_fifth_key_acquires_and_rereads_the_positive_answer_and_both_carried_marks_survive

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

open Seeker.Home263 (before earlyWord)
open Seeker.Persistence270 (repeatable appendCount)
open Seeker.Fork240 (hops close)

theorem sameCount {M : Type} [AddCommMonoid M]
    (T : {a b : Ctx} → Word Fr a b → M)
    (app : ∀ {a b c : Ctx} (u : Word Fr a b) (v : Word Fr b c),
      T (u.append v) = T u + T v) (empty : T (.nil gTwo) = 0) (m : Memory) :
    T (matched m false) = T (matched m true) := by
  have first : earlyWord true = make := rfl
  have last : earlyWord false = .nil gTwo := rfl
  simp only [matched,service,launch,toStart,before,app,Bool.not_false,Bool.not_true,
    first,last,empty,add_zero]
  ac_rfl

theorem equalOccurrences (m : Memory) :
    changeCount gTwo (matched m false) = changeCount gTwo (matched m true) :=
  sameCount (changeCount gTwo) appendCount rfl m

theorem bothOrders (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (e : Bool) :
    history C hr (src m) (matched m e) (ready (atGate m e)) four 4 := by
  obtain ⟨_,_,_,_,_,stepAt,h⟩ := fourService C hc hr m e
  have last : Executes step (earlyWord (!e)) (ready (atGate m e)) (ready (atGate m e)) := by
    cases e
    · exact repeatable _ _ stepAt
    · rfl
  have run : Executes step (matched m e) (src m) (ready (atGate m e)) :=
    (executes_append step _ _ _ _).mpr ⟨_,h.1,last⟩
  have sub : charge (earlyWord (!e)) ⊆ keys := by
    cases e
    · rw [← Write259.price C hc hr m true,Write259.toRecord,charge_append]
      exact Finset.subset_union_right
    · exact Finset.empty_subset _
  have cost : charge (matched m e) = four := by
    rw [matched,charge_append,h.2.2.1]
    exact Finset.union_eq_left.mpr (Finset.Subset.trans sub (Finset.subset_insert _ _))
  exact ⟨run,h.2.1,cost,Relative225.price C _ _ _ run _ cost _ amounts.1⟩

theorem payNext (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (e : Bool) :
    InClass C gTwo (src m) ⟨gTwo,(matched m e).append next⟩ ↔
      e = false ∧ 5 ≤ cap C gTwo := by
  rw [(bothOrders C hc hr m e).2.2.2.2.2 next,priceNext,Finset.union_comm,
    Finset.singleton_union,show insert (Sum.inl extra) four = five from rfl,amounts.2]
  apply and_congr_left
  intro _
  cases e
  · exact iff_of_true ⟨_,(acquire C hc hr m).2.2.2.2.1⟩ rfl
  · refine iff_of_false ?_ (by decide)
    rintro ⟨z,h⟩
    obtain ⟨y,a,_⟩ := (executes_append step _ _ _ _).mp h
    exact dark C hc hr m ((Source241.queryRun _).mp ⟨y,a⟩)

theorem paidWitness (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    history C hr (src m) ((matched m false).append next)
      (doneRoom (ready (atGate m false))) five 5 := by
  have left := bothOrders C hc hr m false
  obtain ⟨_,_,_,_,b,r⟩ := acquire C hc hr m
  have run := (executes_append step _ next (src m) (doneRoom (ready (atGate m false)))).mpr
    ⟨_,left.1,b⟩
  have price : charge ((matched m false).append next) = five := by
    rw [charge_append,left.2.2.1,priceNext,Finset.union_comm,Finset.singleton_union]
    rfl
  exact ⟨run,r.2.1,price,Relative225.price C _ _ _ run _ price _ amounts.2⟩

end Seeker.Witness271
