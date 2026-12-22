/-
name: APFVoid_a_delivery_that_draws_and_then_turns_back_allows_the_knock_after_it_at_one_eps_and_not_before_it
title: A delivery that draws and then turns back allows the knock after it at one eps, and not before it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, a knock carried through a delivery on held rings, Closet 7fda253ba, void/knock-through-delivery, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 On two held rings, a word that draws one reading and then turns the second ring back.
 1. late: the word and then the carried knock is allowed, and its bill is eps.
 2. early: with the same knock first, the draw in the middle cannot be made.
note: So the check at every cut is needed: the last cut alone is not enough. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_TwoHeldRingsADrawAndATurnBack
import Theorems.Thm_APFVoid_a_knock_of_some_rings_but_not_all_never_becomes_a_knock_of_the_whole_context_through_any_delivery_and_one_paid_draw_tells_them_apart
import Definitions.Def_APFVoid_AllRingsSomeButNotAllAndFourRingsPlacedTwoAndTwo

set_option autoImplicit false

namespace Astra.DeliveredKnock

open APFPaper1.Continuation APFSib.MobiusOccupant.ContextHoldReach

open APFBuilder.K1OnHeldRings APFSib.HeldRingWorld APFBuilder.OccupantRebuilt

namespace GuardExample

/-- The late turn runs, retaining exactly the one drawn reading. -/
theorem late (eps : NNReal) (C : ℕ → NNReal) (cap : eps ≤ C 1) :
    let w := deliver.append (localStep (carried deliver dataRing))
    CtM plain eps C 1 start ⟨1,w⟩ ∧ calibration eps 1 (resource 1 ⟨1,w⟩) = eps := by
  intro w
  let a : StM plain 1 := (start.1,{cell})
  let b : StM plain 1 := (back.act a.1,{cell})
  let c : StM plain 1 := ((knock (carried deliver dataRing)).act b.1,{cell})
  have d : stepM plain 1 1 (.draw cell) start a := ⟨rfl,by decide⟩
  have t : stepM plain 1 1 (.hold back) a b := by
    refine ⟨rfl,?_⟩
    intro i hi
    have q : i=cell := Finset.mem_singleton.mp hi
    subst i
    decide
  have k : stepM plain 1 1 (.hold (knock (carried deliver dataRing))) b c := by
    refine ⟨rfl,?_⟩
    intro i hi
    have q : i=cell := Finset.mem_singleton.mp hi
    subst i
    decide
  have cost : calibration eps 1 (resource 1 ⟨1,w⟩) = eps := by
    simp [w,deliver,localStep,Word.single,Word.append,calibration,resource,keptByFragments,keptFrag]
  exact ⟨⟨⟨c,a,d,b,t,c,k,rfl⟩,cost.le.trans cap⟩,cost⟩

/-- With the same knock first, the intermediate drawing cannot execute. -/
theorem early : ¬ ∃ y, Executes (stepM plain) ((localStep dataRing).append deliver) start y := by
  rintro ⟨y,mid,⟨rfl,_⟩,after,⟨_,hit⟩,_⟩
  have no : readAgainst ((knock dataRing).act start.1) cell = false := by decide
  exact Bool.false_ne_true (no.symm.trans hit)

end GuardExample

end Astra.DeliveredKnock
