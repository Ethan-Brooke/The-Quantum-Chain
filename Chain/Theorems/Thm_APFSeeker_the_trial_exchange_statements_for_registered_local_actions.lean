/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_the_trial_exchange_statements_for_registered_local_actions
title: Trial exchange in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, TrialExchange146.lean and its original source and build records.
statement: Establishes trial exchange results for registered local actions, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_ledger_exchange_statements_for_registered_local_actions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open APFOne.OccupiedFlight (charge)

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (keys)

open Seeker.TwoHomes145 (remote extra closed checked)

namespace Seeker.Exchange146

private theorem fixedPair (p : V3) : keySwap (TurnWriter.pairKey p) = TurnWriter.pairKey p := rfl

private theorem testPair (r : TiedGrid.Rc) (p : V3) :
    keySwap r = TurnWriter.pairKey p ↔ r = TurnWriter.pairKey p := by
  constructor
  · intro e
    exact (twiceKey r).symm.trans ((congrArg keySwap e).trans (fixedPair p))
  · rintro rfl
    exact fixedPair p

theorem closedSwap (m : Seeker.Contact.Memory) : room (closed m) = CornerScalar.state (-1,0) (closed m) := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · funext k
    change Function.update (fun r => decide (r = TurnWriter.pairKey site)) (TurnWriter.pairKey remote) true
       (keySwap k) = Function.update (fun r => decide (r = TurnWriter.pairKey site)) (TurnWriter.pairKey remote) true k
    by_cases h : k = TurnWriter.pairKey remote
    · rw [h,fixedPair]
    · rw [Function.update_of_ne h,Function.update_of_ne (fun e => h ((testPair _ _).mp e))]
      simp only [testPair]
  · change flipField (TwoWaysGrid.madePairF remote false (TwoHomes145.arrived (Derivation.flatFinish m)).1.2) =
      CornerScalar.field (-1,0) (TwoWaysGrid.madePairF remote false (TwoHomes145.arrived (Derivation.flatFinish m)).1.2)
    simp only [TwoWaysGrid.madePairF,TwoHomes145.arrivals]
    funext p q
    by_cases hp : p = remote <;> by_cases hq : q = remote <;>
      simp [flipField,CornerScalar.field,TwoWaysGrid.onlyAtJ,hp,hq] <;> rfl

theorem sameCut {j : Ctx} (u : Word Fr gTwo j) (m : Seeker.Contact.Memory) :
    (∃ z, Executes step (word u) (closed m) z) ↔ ∃ z, Executes step u (closed m) z := by
  have matched := possibleWord u (closed m)
  rw [closedSwap] at matched
  exact (CornerScalar.word (-1,0) (by decide) (word u) (closed m)).symm.trans matched

theorem paid {j : Ctx} (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (m : Seeker.Contact.Memory) (u : Word Fr gTwo j) :
    let source := FirstPairRecord.start site b m
    InClass C gTwo source ⟨cx j,checked.append (word u)⟩ ↔
    InClass C gTwo source ⟨j,checked.append u⟩ := by
  intro source
  obtain ⟨_,_,_,_,continuation⟩ := TwoHomes145.observed C hc hr b m
  exact (continuation (word u)).trans ((and_congr (sameCut u m)
    (Iff.of_eq (congrArg (fun n => n ≤ cap C gTwo) (fullBill u)))).trans (continuation u).symm)

end Seeker.Exchange146
