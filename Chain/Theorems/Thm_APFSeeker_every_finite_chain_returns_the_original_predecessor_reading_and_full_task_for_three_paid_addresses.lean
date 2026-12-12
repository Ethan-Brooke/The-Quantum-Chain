/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_every_finite_chain_returns_the_original_predecessor_reading_and_full_task_for_three_paid_addresses
title: One original service and any finite number of repeats return the predecessor reading for three keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, Seeker 111A item 3, original APFOne fragments.
status: Original supplied world, two instrumented depths, fixed pair of positive actions.
statement: The whole named history includes one actual service, every complete pair and the final return. It pays exactly the original keys. All suffixes start at its reached endpoint and count the union with those keys.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_original_service_sustains_the_same_exclusive_pair_for_every_finite_number_of_cycles

set_option autoImplicit false
open LawsOfForm APFMark.Inside APFPaper1.Continuation APFPaper6
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.CornerScalar (state)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord zeroGain flatFinish)
open Seeker.Service097 (LocalWord priced97)
open Seeker.Lineage091 (flightWord91 lapRuns91 move91)
open Seeker.Orbit101 (room101)
open Seeker.Order102 (previous102)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

namespace Seeker.Offer115

theorem priceChain (b : Bool) (events : List (Bool × Bool)) (a d : Bool) :
    charge (chain b events a d) = keys := by
  have old (u v : Bool) : charge (outward b) ⊆ keys ∧ charge (back u v) ⊆ keys := by
    have h := (costs b u v).1
    change charge (Seeker.Coupling.trial.append ((outward b).append (back u v))) = keys at h
    rwa [charge_append,Seeker.Coupling.cost.2.1,Finset.union_eq_left,charge_append,
      Finset.union_subset_iff] at h
  have alone (u v : Bool) : charge (pairWord u v) ⊆ keys := by
    have h := (old u v).2
    rw [show back u v = (pairWord u v).append (stamp true) from rfl,charge_append] at h
    exact Finset.Subset.trans Finset.subset_union_left h
  have hs : charge stride ⊆ keys := by
    have h := alone a d
    change charge ((Word.single (gate a)).append (stride.append (Word.single (gate d)))) ⊆ keys at h
    rw [charge_append,charge_append] at h
    exact Finset.Subset.trans Finset.subset_union_left (Finset.Subset.trans Finset.subset_union_right h)
  have paid : charge (train events) ⊆ keys := by
    induction events with
    | nil => exact Finset.empty_subset _
    | cons e _ ih =>
      rcases e with ⟨u,v⟩
      rw [train,charge_append,charge_append]
      exact Finset.union_subset (alone u v) (Finset.union_subset hs ih)
  change charge (Seeker.Coupling.trial.append
    ((outward b).append ((train events).append (back a d)))) = keys
  rw [charge_append,Seeker.Coupling.cost.2.1,Finset.union_eq_left,charge_append,charge_append]
  exact Finset.union_subset (old a d).1 (Finset.union_subset paid (old a d).2)

theorem stopPair {x y s : Room} {b : Bool} (run : Executes step sameWord.val.2 x y)
    (ready : atPair b y s) :
    let z := mark true (afterPair b (!b) s)
    Executes step (back b (!b)) s z ∧ ReturnTest.agrees z (returned b y) ∧
    z.1.1 = y.1.1 ∧ z.2.2 = y.2.2 ∧ z.2.1 1 = y.2.1 1 := by
  intro z
  have grid : z.1 = (returned b y).1 := gateGrid (!b) (strideGrid (gateGrid b ready.1))
  have inside : z.2.2 = y.2.2 := by cases b <;> exact ready.2.1
  have other : z.2.1 1 = y.2.1 1 := by cases b <;> exact ready.2.2.1
  obtain ⟨_,inner,one,book⟩ := sameReadings run b
  refine ⟨?_,⟨grid,?_,?_⟩,?_,inside,other⟩
  · rw [show back b (!b) = (pairWord b (!b)).append (stamp true) from rfl]
    exact (executes_append step _ _ _ _).2 ⟨_,
      (pairExec run ready b (!b) _).2 ⟨rfl,rfl,rfl⟩,runStamp true _⟩
  · intro i
    change Fin 2 at i
    fin_cases i
    · rfl
    · exact congrArg value (other.trans one.symm)
  · intro j
    rw [inside,inner]
  · rw [grid,book]

theorem scalePredecessor (C : NNReal) (y : Room) (b : Bool) (n : ℕ) :
    InClass C gTwo (room101 (previous102 b) ((state zeroGain)^[n] y)) =
      InClass C gTwo (room101 (previous102 b) y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have shift (v : Room) : room101 (previous102 b) (state zeroGain v) =
        state zeroGain (room101 (previous102 b) v) := by
      cases b
      · rfl
      · exact Prod.ext (scaledFlight v) rfl
    rw [shift,CornerScalar.profile C zeroGain (by decide)]
    exact ih

/-- The event list is a record of the path considered by the theorem. There
is no operation to load this list into the receiver. No arbitrary-depth inverse
is asserted. The depth is one or two, and the number of repeats is arbitrary. -/
theorem repeated115 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side b : Bool)
    (m : Seeker.Contact.Memory) (n : ℕ) :
    let x := FirstPairRecord.start site side m
    let y := flatFinish m
    let p := chain b (List.replicate n (b,!b)) b (!b)
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step sameWord.val.2 x y ∧ InClass C gTwo x sameWord.val ∧ satisfies C hr y ∧
    ∃ z, Executes step p x z ∧ InClass C gTwo x ⟨gTwo,p⟩ ∧ satisfies C hr z ∧
    InClass C gTwo z = InClass C gTwo (room101 (previous102 b) y) ∧
    z.1.1 = y.1.1 ∧ z.2.2 = y.2.2 ∧ z.2.1 1 = y.2.1 1 ∧
    charge p = keys ∧ (∀ ε, bill86 ε p = 3*ε) ∧
    ∀ {t : APFOne.Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,p.append u⟩ ↔
      (∃ v, Executes step u z v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  intro x y p
  obtain ⟨_,present,_,member,_,_,_,ad,exec,_,met⟩ := Seeker.Pair083.occupied83 C hc hr side m
  have run : Executes step sameWord.val.2 x y := exec
  let events := List.replicate n (b,!b)
  obtain ⟨possible,scaled,outputs⟩ := trainIff run (basePair run b) events
  obtain ⟨s,h⟩ := possible.2 (by simp [events])
  obtain ⟨tail,agree,book,inside,other⟩ := stopPair scaled (outputs s h)
  let z := mark true (afterPair b (!b) s)
  have go : Executes step p x z := (executes_append step _ _ _ _).2 ⟨_,run,
    (executes_append step _ _ _ _).2 ⟨_,reachFirst b y,
    (executes_append step _ _ _ _).2 ⟨_,h,tail⟩⟩⟩
  have prof := (ReturnTest.agree_gives_same_profile C _ _ agree).trans
    ((restore C hr scaled b).1.trans (scalePredecessor C y b events.length))
  have clsEq : Seeker.Return.cls C z = Seeker.Return.cls C (room101 (previous102 b) y) :=
    Quot.sound prof
  have paid := priceChain b events b (!b)
  have keep (k : ℕ) : ((state zeroGain)^[k] y).1.1 = y.1.1 ∧ ((state zeroGain)^[k] y).2 = y.2 := by
    induction k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih
  obtain ⟨bk,mk⟩ := keep events.length
  refine ⟨present,member,run,ad,met,z,go,⟨⟨_,go⟩,?_⟩,?_,prof,book.trans bk,
    inside.trans (congrArg Prod.snd mk),other.trans (congrArg (fun r => r.1 1) mk),
    paid,priced97 _ paid,fun u => Seeker.Ring109.suffixAfterThreeKeys C _ go paid u⟩
  · change calibration gTwo (charge p) ≤ cap C gTwo
    rw [show charge p = keys from paid]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · intro t ht
    rw [clsEq]
    exact Seeker.Home100.taskOnFlight C hr run _ t ht

end Seeker.Offer115
