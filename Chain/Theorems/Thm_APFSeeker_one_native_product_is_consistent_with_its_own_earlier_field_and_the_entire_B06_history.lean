/-
APF Foundation Ledger — private research, Seeker 243
name: APFSeeker_one_native_product_is_consistent_with_its_own_earlier_field_and_the_entire_B06_history
title: The two actual modulator numbers specify a matched input independently of the first write and the service costs three keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Knock132 and Seeker 242.
statement: The two actual modulator numbers specify a matched input independently of the first write and the service costs three keys. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_actual_knocks_leave_the_grid_alone_and_have_the_same_mark_trace_on_any_input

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

theorem rejoinRun (C : NNReal) (k : Fin 2) (u : Joint2) :
    let s := prior (initial u)
    Executes step (rejoin k) s (CornerScalar.state (8,0) (initial u)) ∧ charge (rejoin k) ⊆ keys := by
  intro s
  obtain ⟨r,p⟩ := backAtInput k s rfl
  obtain ⟨c,f,_⟩ := focus C (initial u)
  refine ⟨(executes_append step ((twice k).append reset) (FieldLap130.lap false) _ _).mpr
    ⟨s,r,f⟩,?_⟩
  rw [rejoin,charge_append,c,Finset.union_empty]
  exact p

theorem fromProduct (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (k : Fin 2) (u : Joint2)
    (good : opposed u ∧ alive u) :
    let s := prior (initial u)
    let y := CornerScalar.state (8,0) (initial u)
    let w := (rejoin k).append Coupling.trial
    reaches C hr y ∧ InClass C gTwo s ⟨gTwo,w⟩ ∧ history C hr s w (ready y) keys 3 := by
  intro s y w
  obtain ⟨e,c⟩ := rejoinRun C k u
  have hit := (scaled C hc hr u).mpr good
  have tail := hit.2.1
  have ex : Executes step w s (ready y) :=
    (executes_append step (rejoin k) Coupling.trial _ _).mpr ⟨_,e,tail.1⟩
  have paid : charge w = keys := by
    unfold w
    rw [charge_append,tail.2.2.1,Finset.union_eq_right.mpr c]
  have price := Relative225.price C _ _ _ ex keys paid 3 basic
  exact ⟨hit,price.2.1.mpr (capacity C hc),ex,tail.2.1,paid,price⟩

/-- Choose the numerical source using only the common initial memory, even on
a zero comparison grid. The prepared trial really realizes that same ordered
pair product. Its field is initial data, not the output of the two knocks. -/
theorem selfConsistent (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (k : Fin 2) :
    let ref := LoadedInlet.blank named83 (fun _ _ => zeroJ)
    let u := pairOf (native (Return.settled ref).2) (native (twiceAt k ref).2)
    let s := prior (initial u)
    let y := CornerScalar.state (8,0) (initial u)
    let w := (rejoin k).append Coupling.trial
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    Executes step (twice k) s (twiceAt k s) ∧ (twiceAt k s).1 = s.1 ∧
    u = pairOf (native (Return.settled s).2) (native (twiceAt k s).2) ∧
    Executes step (rejoin k) s y ∧ reaches C hr y ∧
    InClass C gTwo s ⟨gTwo,w⟩ ∧ history C hr s w (ready y) keys 3 := by
  intro ref u s y w
  obtain ⟨member,proto,wid,_⟩ := named241 C hc hr true k
  have a := runTwice k s
  exact ⟨member,proto,wid,a.1,a.2.2.1,sameProduct k ref s rfl,
    (rejoinRun C k u).1,fromProduct C hc hr k u (realPair k ref).2⟩

/-- The very same two knocks and fixed reset also serve crossed input. -/
theorem doubleControl (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (k : Fin 2) (i j : Bool) :
    let s := earlier i j
    let y := focused i j
    let w := (rejoin k).append Coupling.trial
    Executes step (twice k) s (twiceAt k s) ∧ (twiceAt k s).1 = s.1 ∧
    Executes step (rejoin k) s y ∧
    (Return.cls C (written y) = (alignTwo C hr site).carrier ↔ i = j) ∧
    InClass C gTwo s ⟨gTwo,w⟩ ∧ history C hr s w (ready y) keys 3 := by
  intro s y w
  have a := runTwice k s
  obtain ⟨e,c⟩ := rejoinRun C k (factors i j)
  exact ⟨a.1,a.2.2.1,e,(service C hc hr i j).2.2.2,includingPrefix C hc hr i j (rejoin k) e c⟩

end Seeker.Raw243
