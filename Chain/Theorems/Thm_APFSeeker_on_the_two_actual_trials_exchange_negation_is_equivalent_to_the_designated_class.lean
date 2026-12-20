/-
APF Foundation Ledger — private research, Seeker 265
name: APFSeeker_on_the_two_actual_trials_exchange_negation_is_equivalent_to_the_designated_class
title: On these two histories the exchange sign is equivalent to the old writer class and to cancellation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Fork240, Source242, Home263 and Order264.
statement: On these two histories the exchange sign is equivalent to the old writer class and to cancellation. Supplied original world and source. The source and the two approach lengths are given.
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

open Seeker.Fork240 (pos joined hit)

/-- The antecedent is exactly the vanishing of the two same-heading entries. -/
theorem exchange (j : Joint2) (a : (j.1.r,j.1.x) = (0,0)) (b : (j.2.y,j.2.z) = (0,0)) :
    swapJ j = joint (-1,0) j ↔ j.2.r = -j.1.y ∧ j.2.x = -j.1.z := by
  simp only [Prod.mk.injEq] at a b
  simp [swapJ,joint,num,cmul,Num4.ext_iff]
  omega

/-- A test of the sign equation on the reached fields. No physical swap or
identification of the two ways as copies is assumed or supplied. -/
theorem sign (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i t : Bool) :
    let y := finish m t
    let j := y.1.2 site site
    let a := ((joined y).1.2 (pos true) (pos true)).1
    history C hr (src m) (cornerPath m i t) y keys 3 ∧
    (swapJ j = joint (-1,0) j ↔ (a.r,a.x) = (0,0)) ∧
    (swapJ j = joint (-1,0) j ↔ t = true) ∧
    (swapJ j = joint (-1,0) j ↔ cls C (written (start m t false)) =
      (alignTwo C hr site).carrier) ∧
    (swapJ j = joint (-1,0) j ↔ ¬ runs hit (joined y)) := by
  intro y j a
  obtain ⟨_,left,right,_,e⟩ := Order264.coincidence m t
  obtain ⟨_,_,_,_,_,_,_,_,_,hist,_,_,_,_,_,c,_,z,g⟩ :=
    Order264.independent C hc hr m i t
  have law := (exchange j left right).trans e.symm
  have select := law.trans z
  refine ⟨hist,law,select,select.trans c.symm,select.trans ?_⟩
  rw [show runs hit (joined y) ↔ t = false from g]
  cases t <;> decide

end Seeker.Next265
