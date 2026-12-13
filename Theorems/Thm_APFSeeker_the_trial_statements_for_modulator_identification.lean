/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_the_trial_statements_for_modulator_identification
title: Trial in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, Trial150.lean and its original source and build records.
statement: Establishes trial results for modulator identification, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheTrialForModulatorIdentification

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (Room keys)

open Seeker.Domain089 (afterService89 serveThenSettle89)

open Seeker.Pair083 (named83 reached83)

open Seeker.Return (satisfies)

open Seeker.Prepare150 (knocks reached)

open Seeker.Split150 (pre mid)

open Seeker.Price086 (bill86)

namespace Seeker.Trial150

theorem beforeRuns (b : Bool) (k : Fin 2) (n : Nat)
    (served : Executes step serveThenSettle89 (launch b) home) :
    Executes step (before k n) (launch b) (mid k (reached k n home)) := by
  apply (executes_append step _ _ _ _).2
  exact ⟨_, (executes_append step _ _ _ _).2 ⟨_,served,Prepare150.runs k home n⟩,
    Split150.preRuns k _⟩

theorem priceKeys (k : Fin 2) (n : Nat) (w : LocalWord)
    (spent : charge serveThenSettle89 = keys) (hw : charge w ⊆ keys) :
    charge (history k n w) = keys := by
  have hp : charge (pre k) ⊆ keys := by
    rw [Split150.preCharge,← Knock132.nativeCharge]
    exact Knock132.nativeCost k
  simp only [history,before,charge_append,spent,Split150.tailCharge,Finset.union_empty,
    Finset.union_eq_left.mpr (Prepare150.cost k n),Finset.union_eq_left.mpr hp,
    Finset.union_eq_left.mpr hw]

theorem sameEnd {w : LocalWord} {s a b : Room}
    (ha : Executes step w s a) (hb : Executes step w s b) : a = b :=
  (reached83 w ha).symm.trans (reached83 w hb)

theorem cutIff (b : Bool) (k : Fin 2) (n : Nat) (w : LocalWord) (ok : Prop)
    (served : Executes step serveThenSettle89 (launch b) home)
    (probe : ∀ t, Executes step w (mid k (reached k n home)) t ↔
      ok ∧ t = mid k (reached k n home)) (z : Room) :
    Executes step (history k n w) (launch b) z ↔ ok ∧ z = Knock132.after k (reached k n home) := by
  have stem := beforeRuns b k n served
  have finish := Split150.tailRuns k (reached k n home)
  constructor
  · intro h
    obtain ⟨m,hw,ht⟩ := (executes_append step _ _ _ _).mp h
    obtain ⟨q,hb,hq⟩ := (executes_append step _ _ _ _).mp hw
    have e := sameEnd hb stem
    subst q
    obtain ⟨yes,restored⟩ := (probe m).mp hq
    subst m
    exact ⟨yes,sameEnd ht finish⟩
  · rintro ⟨yes,rfl⟩
    exact (executes_append step _ _ _ _).2 ⟨_, (executes_append step _ _ _ _).2
      ⟨_,stem,(probe _).2 ⟨yes,rfl⟩⟩, finish⟩

theorem finish (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (k : Fin 2) (n : Nat) (w : LocalWord) (hw : charge w ⊆ keys)
    (probe : ∀ t, Executes step w (mid k (reached k n home)) t ↔
        True ∧ t = mid k (reached k n home)) :
    Complete C hr b (history k n w) (Knock132.after k (reached k n home)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,served,allowed,spent,_,taskS,_,_⟩ :=
    Domain089.namedFirst89 C hc hr b
  have run := (cutIff b k n w True served probe _).2 ⟨trivial,rfl⟩
  have price := priceKeys k n w spent hw
  have capKeys := allowed.2
  change calibration gTwo (charge serveThenSettle89) ≤ cap C gTwo at capKeys
  rw [spent] at capKeys
  refine ⟨run,⟨⟨_,run⟩,?_⟩,?_,price,?_,?_⟩
  · change calibration gTwo (charge (history k n w)) ≤ cap C gTwo
    rwa [price]
  · apply Knock132.keepTask
    · intro i
      rw [Prepare150.own]
      exact Knock132.ownAtSettlement named83 i
    · exact Prepare150.task C hr k n _ (Knock132.ownAtSettlement named83) taskS
  · intro ε
    change ε * calibration gTwo (charge _) = 3 * ε
    rw [price,ServingMotion.exact_bill site,mul_comm]
  · intro t u
    rw [Close124.fitsAfter C _ run,price]

end Seeker.Trial150
