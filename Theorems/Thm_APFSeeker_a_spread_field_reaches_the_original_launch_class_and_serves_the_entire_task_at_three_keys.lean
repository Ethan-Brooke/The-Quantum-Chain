/-
APF Foundation Ledger — private research, Seeker 242
name: APFSeeker_a_spread_field_reaches_the_original_launch_class_and_serves_the_entire_task_at_three_keys
title: The same typed lap supplies the target class and preserves the original service with its entire three-key bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord and Seeker 241.
statement: The same typed lap supplies the target class and preserves the original service with its entire three-key bill. The original world and its typed words are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_three_native_ticks_deliver_eight_times_any_grid_from_a_unique_earlier_field

set_option autoImplicit false

namespace Seeker.Source242

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond swapJ openAt openSecondAt)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay SideOpen)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.Coupling (height)
open Seeker.Fork240 Seeker.Source241

open APFOne.CornerScalar (field joint num state)
open Seeker.FieldLap130 (lap)

theorem focus (C : NNReal) (x : Room) :
    charge (lap false) = ∅ ∧
    Executes step (lap false) (prior x) (state (8,0) x) ∧
    Return.cls C (state (8,0) x) = Return.cls C x := by
  have eq : FieldLap130.afterLap false (prior x) = state (8,0) x :=
    Prod.ext (Prod.ext rfl (deliver _)) rfl
  exact ⟨FieldLap130.cost _,by rw [← eq]; exact FieldLap130.run false (prior x),
    CornerScalar.physical C _ (by decide) x⟩

theorem scaled (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (j : Joint2) :
    reaches C hr (state (8,0) (initial j)) ↔ opposed j ∧ alive j := by
  have eq : state (8,0) (initial j) = initial (joint (8,0) j) :=
    Prod.ext (Prod.ext rfl (CornerScalar.localized _ _ _ _).symm) rfl
  rw [eq,iffTarget C hc hr]
  simp [opposed,alive,joint,num,TwoWays.cmul]
  omega

theorem launchClass (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i j : Bool) :
    reaches C hr (state (8,0) (cross i j)) ↔ i = j :=
  (scaled C hc hr (factors i j)).trans
    ((iffTarget C hc hr (factors i j)).symm.trans (matchingIff C hc hr i j))

/-- The word from the earlier field includes preparation. The old protocol member
is still the suffix. No construction cost for the specified earlier grid is asserted. -/
theorem named242 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i : Bool) :
    let x := prior (start i)
    let y := state (8,0) (start i)
    let w := (lap false).append Coupling.trial
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    charge (lap false) = ∅ ∧ Executes step (lap false) x y ∧
    Return.cls C y = Return.cls C (start i) ∧ reaches C hr y ∧
    InClass C gTwo x ⟨gTwo,w⟩ ∧ history C hr x w (ready y) keys 3 := by
  intro x y w
  obtain ⟨member,proto,id,_⟩ := named241 C hc hr i 0
  obtain ⟨cost,run,eq⟩ := focus C (start i)
  have hit : reaches C hr y := by
    unfold y
    rw [← originalFactor]
    exact (launchClass C hc hr i i).mpr rfl
  have tail := hit.2.1
  have ex : Executes step w x (ready y) :=
    (executes_append step _ _ _ _).mpr ⟨y,run,tail.1⟩
  have paid : charge w = keys := by
    unfold w
    rw [charge_append,cost,Finset.empty_union,tail.2.2.1]
  have price := Relative225.price C _ _ _ ex keys paid 3 basic
  exact ⟨member,proto,id,cost,run,eq,hit,price.2.1.mpr (capacity C hc),ex,tail.2.1,paid,price⟩

end Seeker.Source242
