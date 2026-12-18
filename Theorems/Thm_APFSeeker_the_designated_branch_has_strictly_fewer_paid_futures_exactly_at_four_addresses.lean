/-
APF Foundation Ledger — private research, Seeker 265
name: APFSeeker_the_designated_branch_has_strictly_fewer_paid_futures_exactly_at_four_addresses
title: The fixed positive test witnesses strict inclusion of the paid futures exactly at four addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Fork240, Source242, Home263 and Order264.
statement: The fixed positive test witnesses strict inclusion of the paid futures exactly at four addresses. Supplied original world and source. The source and the two approach lengths are given.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_whole_spent_union_preserves_the_inclusion_and_all_old_key_answers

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

open Seeker.Fork240 (probe hops close fourKeys endRoom joined hit extra)

theorem fixed (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i t : Bool) :
    paid C m i t ((hops.append probe).append close) ↔
      t = false ∧ 4 ≤ cap C gTwo := by
  unfold paid cornerPath
  have h := (Order264.offered C hc hr m i t).2
  simp only [Order264.cornerTest,Fork240.readout,Fork240.launch,Word.append_assoc] at h ⊢
  exact h

theorem boundary (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i j : Bool) :
    (∀ u : WordFrom Fr gTwo, paid C m i true u.2 ↔ paid C m j false u.2) ↔
      cap C gTwo < 4 := by
  constructor
  · intro e
    have k := e ⟨gTwo,(hops.append probe).append close⟩
    change paid C m i true ((hops.append probe).append close) ↔
      paid C m j false ((hops.append probe).append close) at k
    rw [fixed C hc hr,fixed C hc hr] at k
    exact lt_of_not_ge fun big => (show true ≠ false by decide) (k.mpr ⟨rfl,big⟩).1
  · intro small u
    refine ⟨inclusion C hc hr m i j _,fun ok => ?_⟩
    have h : ((charge ((cornerPath m j false).append u.2)).card : NNReal) < 4 :=
      lt_of_le_of_lt ok.2 small
    have count : (charge ((cornerPath m j false).append u.2)).card < 4 := by exact_mod_cast h
    have p := (Order264.cornerBill C hc hr m j false).1
    exact (old C hc hr m i j u.2 ((Before117.paidKeys _ _ p).mp (by omega))).mpr ok

theorem separation (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i j : Bool) :
    let w := (hops.append probe).append close
    let s := joined (finish m false)
    let v := act hit s
    ¬ can w (finish m true) ∧
    s.1.1 extra = false ∧ Executes step probe s v ∧ v.1.1 extra = true ∧
    history C hr (src m) ((cornerPath m j false).append w) (endRoom v) fourKeys 4 ∧
    ¬ paid C m i true w ∧ (paid C m j false w ↔ 4 ≤ cap C gTwo) := by
  intro w s v
  obtain ⟨a,b,c,h⟩ := Order264.retain C hc hr m j
  have eq (k t : Bool) :
      (cornerPath m k t).append w = Order264.cornerTest m k t := by
    simp only [w,cornerPath,Order264.cornerTest,Fork240.readout,Fork240.launch,Word.append_assoc]
  refine ⟨?_,a,b,c,by rw [eq]; exact h,?_,?_⟩
  · rintro ⟨y,r⟩
    have p : Executes step ((cornerPath m i true).append w) (src m) y :=
      (executes_append step _ _ _ _).mpr
        ⟨_,(served C hc hr m i true).2.2.2.2.2.1.1,r⟩
    rw [eq] at p
    exact (show true ≠ false by decide) ((Order264.offered C hc hr m i true).1.mp ⟨_,p⟩)
  · exact fun q => (show true ≠ false by decide) ((fixed C hc hr m i true).mp q).1
  · exact (fixed C hc hr m j false).trans (and_iff_right rfl)

end Seeker.Next265
