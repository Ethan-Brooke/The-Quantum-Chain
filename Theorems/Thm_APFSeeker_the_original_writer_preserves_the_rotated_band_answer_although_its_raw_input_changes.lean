/-
APF Foundation Ledger — private research, Seeker 267
name: APFSeeker_the_original_writer_preserves_the_rotated_band_answer_although_its_raw_input_changes
title: The reached band input changes on rotating both frames and the original writer retains exactly the unchanged nonzero projection
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, APFOne, Reference252, Home263 and Order264.
statement: The reached band input changes on rotating both frames and the original writer retains exactly the unchanged nonzero projection. Supplied original world and source. The source and native timing choices are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_actual_reference_gives_a_half_twisted_product_exactly_on_the_designated_approach
import Theorems.Thm_APFSeeker_the_actual_writer_changes_the_exchange_condition_on_the_existing_sixteen_readings

set_option autoImplicit false

namespace Seeker.Raw267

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

open APFPaper6.TwoWays (pairOf)
open APFSib.Exclusion (headTurn)

/-- A correspondence of numbers, not an operation exchanging physical copies. -/
theorem installed (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i : Bool) :
    let u := output (reference m)
    let f : Num4 := ⟨u.1,u.2,u.1,u.2⟩
    let c := (64*u.2,64*u.1)
    let j := here (incoming m true false)
    let k := joint c (pairOf (headTurn f) (headTurn (headTurn f)))
    let w := written (start m true false)
    history C hr (src m) (cornerPath m i true) (ready (start m true false)) keys 3 ∧
    InClass C gTwo (src m) ⟨gTwo,cornerPath m i true⟩ ∧
    j = joint c (pairOf f (headTurn f)) ∧ k = joint (-1,0) (swapJ j) ∧
    ¬ definite j ∧ k ≠ j ∧ gainPair false k = gainPair false j ∧
    gainPair false j = here w ∧ here w ≠ zeroJ ∧
    swapJ (here w) = joint (-1,0) (here w) ∧
    cls C w = (alignTwo C hr site).carrier := by
  intro u f c j k w
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h,g,n,_,e,v,_,_,t,d⟩ := named C hc hr m i true
  have a : j = joint c (pairOf f (headTurn f)) :=
    (show j = arrival (reference m) true from beforeWrite m true false).trans
      (fromRaw (reference m)).1
  have b : k = joint (-1,0) (swapJ j) := by rw [a]; exact turnProduct f c
  have odd : swapJ (here w) = joint (-1,0) (here w) := t.mpr rfl
  have no : k ≠ j := by
    intro q
    have z : joint (-1,0) (swapJ j) = j := b.symm.trans q
    have inv (x : Joint2) : joint (-1,0) (joint (-1,0) x) = x := by
      apply Prod.ext <;> apply Num4.ext <;> simp [joint,num,cmul]
    exact n (Or.inr ((inv (swapJ j)).symm.trans (congrArg (joint (-1,0)) z)))
  have same : gainPair false k = gainPair false j := by
    rw [b,halfTest,← e]
    exact odd
  exact ⟨h,g,a,b,n,no,same,e.symm,v,odd,d.mpr rfl⟩

theorem selection (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (t : Bool) :
    (∃ (c : ℤ × ℤ) (f : Num4),
      here (incoming m t false) = joint c (pairOf f (headTurn f))) ↔
      cls C (written (start m t false)) = (alignTwo C hr site).carrier :=
  (bandIff m t).trans (Home263.carrierIff C hc hr m t false).symm

end Seeker.Raw267
