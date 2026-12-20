/-
APF Foundation Ledger — private research, Seeker 265
name: APFSeeker_the_paid_writer_comparison_from_the_actual_source_has_the_same_fourth_address_threshold
title: The same paid order and cutoff hold from the source through the writer before the keeper
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Fork240, Source242, Home263 and Order264.
statement: The same paid order and cutoff hold from the source through the writer before the keeper. Supplied original world and source. The source and the two approach lengths are given.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_designated_branch_has_strictly_fewer_paid_futures_exactly_at_four_addresses
import Theorems.Thm_APFSeeker_the_designated_writer_class_has_strictly_fewer_standalone_futures

set_option autoImplicit false

namespace Seeker.Next265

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

open Seeker.Order264 (toCorner)
open Seeker.Write259 (make)

/-- Charge the actual prefix through the first writer, before the keeper. -/
theorem writerBudget (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i t : Bool) :
    let w := ((toCorner m i t).append Coupling.motion).append make
    let y := written (start m t false)
    Executes step w (src m) y ∧ charge w = keys ∧
    InClass C gTwo (src m) ⟨gTwo,w⟩ ∧
    w.append (pKeepTwo site).val.2 = cornerPath m i t ∧
    ∀ {g : Ctx} (v : Word Fr gTwo g), InClass C gTwo (src m) ⟨g,w.append v⟩ ↔
      can v y ∧ calibration gTwo (keys ∪ charge v) ≤ cap C gTwo := by
  intro w y
  have go := (Order264.independent C hc hr m i t).2.2.2.2.2.2.1
  have p := Order264.toBoth m i t
  have launch : Executes step ((toCorner m i t).append Coupling.motion)
      (src m) (Match128.six (start m t false)) :=
    (executes_append step _ _ _ _).mpr ⟨_,p.1,Run128.sixRun _⟩
  have ex : Executes step w (src m) y :=
    (executes_append step _ _ _ _).mpr ⟨_,launch,_,go,rfl⟩
  have k : charge w = keys := by
    have oldCost := Write259.price C hc hr m false
    rw [Write259.toRecord,charge_append,charge_append,charge_append,FieldLap130.cost,
      Finset.union_empty] at oldCost
    unfold w
    rw [charge_append,charge_append,p.2]
    exact oldCost
  have b := Relative225.price C _ _ _ ex _ k 3 Fork240.basic
  refine ⟨ex,k,b.2.1.mpr (Fork240.capacity C hc),?_,b.2.2⟩
  unfold w cornerPath Coupling.trial
  rw [Word.append_assoc,Word.append_assoc]
  rfl

theorem writerBoundary (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i j : Bool) :
    let a := ((toCorner m i true).append Coupling.motion).append make
    let b := ((toCorner m j false).append Coupling.motion).append make
    let paidAt := fun (p : Word Fr gTwo gTwo) (u : WordFrom Fr gTwo) =>
      InClass C gTwo (src m) ⟨u.1,p.append u.2⟩
    (∀ u, paidAt a u → paidAt b u) ∧
    ((∀ u, paidAt a u ↔ paidAt b u) ↔ cap C gTwo < 4) := by
  intro a b paidAt
  obtain ⟨_,_,_,ak,aw⟩ := writerBudget C hc hr m i true
  obtain ⟨_,cost,_,bk,bw⟩ := writerBudget C hc hr m j false
  have forwardAt : ∀ u, paidAt a u → paidAt b u := by
    intro u p
    have run := (aw u.2).mp p
    exact (bw u.2).mpr ⟨(atWriter m u.2).1 run.1,run.2⟩
  refine ⟨forwardAt,?_,?_⟩
  · intro agree
    apply (boundary C hc hr m i j).mp
    intro u
    let keep : Word Fr gTwo gTwo := (pKeepTwo site).val.2
    have join (p q : Word Fr gTwo gTwo) (h : p.append keep = q) :
        p.append (keep.append u.2) = q.append u.2 := by
      rw [← h,Word.append_assoc]
    have same := agree ⟨u.1,keep.append u.2⟩
    change InClass C gTwo (src m) ⟨u.1,a.append (keep.append u.2)⟩ ↔
      InClass C gTwo (src m) ⟨u.1,b.append (keep.append u.2)⟩ at same
    rw [join a _ ak,join b _ bk] at same
    exact same
  · intro small u
    refine ⟨forwardAt u,fun ok => ?_⟩
    have h : ((charge (b.append u.2)).card : NNReal) < 4 := lt_of_le_of_lt ok.2 small
    have count : (charge (b.append u.2)).card < 4 := by exact_mod_cast h
    have sub : charge u.2 ⊆ keys := (Before117.paidKeys b u.2 cost).mp (by omega)
    have run := (bw u.2).mp ok
    exact (aw u.2).mpr ⟨(atWriter m u.2).2 sub run.1,run.2⟩

end Seeker.Next265
