/-
APF Foundation Ledger — private research, Seeker 243
name: APFSeeker_the_two_earlier_amplitudes_decide_any_localized_launch_without_a_chosen_product
title: The two earlier amplitudes decide every exactly focused launch without assuming a product or writer answer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Knock132 and Seeker 242.
statement: The two earlier amplitudes decide every exactly focused launch without assuming a product or writer answer. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_earlier_corner_test_and_the_exact_price_of_distinguishing_the_two_services

set_option autoImplicit false

namespace Seeker.Raw243

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.RingTest (D J rev readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFMark.Inside (signZ twoModulators)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242

open APFOne.CornerScalar (field joint num)
open Seeker.FieldLap130 (lap)

/-- Read the three ticks backwards algebraically, with the actual factor eight. -/
theorem pullLap (G : JField) : packet (LoadedInlet.fly G) = field (8,0) G := by
  symm
  apply (uniquePacket _ _).mp
  unfold LoadedInlet.fly
  rw [(CornerScalar.tick _ _ _).2,(CornerScalar.tick _ _ _).2,(CornerScalar.tick _ _ _).2]

/-- Only the spatial focus is prescribed. The eight integer entries of the joint
are free. Neither the factorization nor the original writer class is an input. -/
theorem anyFocus (G : JField) (u : Joint2) (f : LoadedInlet.fly G = onlyAtJ site site u) :
    let a := (G site ⟨-1,-1,-1⟩).2
    let b := (G site ⟨1,1,1⟩).1
    ((a.r,a.x) = (b.r,b.x) ∧ (b.r,b.x) ≠ (0,0)) ↔ opposed u ∧ alive u := by
  have h := pullLap G
  rw [f] at h
  have t := priorTest u
  dsimp only at t
  rw [h] at t
  refine Iff.trans ?_ t
  simp [field,joint,num,TwoWays.cmul]

theorem sourceLaw (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (G : JField) (u : Joint2) (f : LoadedInlet.fly G = onlyAtJ site site u) :
    let a := (G site ⟨-1,-1,-1⟩).2
    let b := (G site ⟨1,1,1⟩).1
    let s := LoadedInlet.blank named83 G
    let w := (lap false).append Coupling.trial
    Executes step (lap false) s (initial u) ∧ charge (lap false) = ∅ ∧
    (((a.r,a.x) = (b.r,b.x) ∧ (b.r,b.x) ≠ (0,0)) ↔
     reaches C hr (initial u) ∧ InClass C gTwo s ⟨gTwo,w⟩ ∧
     history C hr s w (ready (initial u)) keys 3) := by
  intro a b s w
  have eq : FieldLap130.afterLap false s = initial u := Prod.ext (Prod.ext rfl f) rfl
  have e : Executes step (lap false) s (initial u) :=
    Eq.mp (congrArg (fun t : Room => Executes step (lap false) s t) eq) (FieldLap130.run false s)
  have cond := (anyFocus G u f).trans (iffTarget C hc hr u).symm
  refine ⟨e,FieldLap130.cost false,?_,fun h => cond.mpr h.1⟩
  intro h
  have hit := cond.mp h
  have tail := hit.2.1
  have ex : Executes step w s (ready (initial u)) :=
    (executes_append step (lap false) Coupling.trial _ _).mpr ⟨_,e,tail.1⟩
  have paid : charge w = keys := by
    rw [show w = (lap false).append Coupling.trial from rfl,charge_append,
      FieldLap130.cost,Finset.empty_union,tail.2.2.1]
  have price := Relative225.price C _ _ _ ex keys paid 3 basic
  exact ⟨hit,price.2.1.mpr (capacity C hc),ex,tail.2.1,paid,price⟩

end Seeker.Raw243
