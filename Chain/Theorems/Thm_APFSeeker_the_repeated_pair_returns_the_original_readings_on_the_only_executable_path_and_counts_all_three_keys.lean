/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_the_repeated_pair_returns_the_original_readings_on_the_only_executable_path_and_counts_all_three_keys
title: The unique path recovers every original predecessor reading at the full three-key price
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, Seeker 111A item 3, original APFOne fragments.
status: Original supplied world, two instrumented depths, fixed pair of positive actions.
statement: The complete executed path is unique among all four possibilities. It restores the predecessor book, all interiors, all listed readings and all original continuations, including the prefix charge.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_same_two_original_actions_are_exclusive_at_each_end_of_the_middle_flight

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

theorem throughBoth {x y : Room} (run : Executes step sameWord.val.2 x y) (b : Bool) :
    Executes step (history b b (!b)) x (returned b y) := by
  refine (executes_append step _ _ _ _).2 ⟨_,run,
    (executes_append step _ _ _ _).2 ⟨_,reachFirst b y,?_⟩⟩
  refine ⟨act (gate b) (first b y),⟨(firstOnly run b b).2 rfl,rfl⟩,?_⟩
  exact (executes_append step _ _ _ _).2 ⟨_,runStride _,
    act (gate (!b)) (middle b y),⟨(secondOnly run b (!b)).2 rfl,rfl⟩,runStamp true _⟩

theorem onlyPath {x y z : Room} (run : Executes step sameWord.val.2 x y)
    (b a d : Bool) (exec : Executes step (history b a d) x z) :
    a = b ∧ d = !b ∧ z = returned b y := by
  obtain ⟨s,r,p⟩ := (executes_append step _ _ _ _).1 exec
  have hs := (Seeker.Pair083.reached83 _ r).symm.trans (Seeker.Pair083.reached83 _ run)
  subst s
  obtain ⟨t,r₁,p₁⟩ := (executes_append step _ _ _ _).1 p
  have ht := (Seeker.Pair083.reached83 _ r₁).symm.trans (Seeker.Pair083.reached83 _ (reachFirst b y))
  subst t
  obtain ⟨_,⟨live,rfl⟩,rest⟩ := p₁
  have h := (firstOnly run b a).1 live
  subst a
  obtain ⟨v,go,_,⟨ok,_⟩,_⟩ := (executes_append step _ _ _ _).1 rest
  have hv : v = middle b y :=
    (Seeker.Pair083.reached83 _ go).symm.trans (Seeker.Pair083.reached83 _ (runStride _))
  subst v
  have k := (secondOnly run b d).1 ok
  subst d
  exact ⟨rfl,rfl,(Seeker.Pair083.reached83 _ exec).symm.trans
    (Seeker.Pair083.reached83 _ (throughBoth run b))⟩

theorem sameReadings {x y : Room} (run : Executes step sameWord.val.2 x y) (b : Bool) :
    ReturnTest.agrees (returned b y) (state zeroGain (room101 (previous102 b) y)) ∧
    (returned b y).2.2 = y.2.2 ∧ (returned b y).2.1 1 = y.2.1 1 ∧
    (returned b y).1.1 = y.1.1 := by
  refine ⟨⟨predecessor run b,?_,?_⟩,?_,?_,?_⟩
  · intro i
    change Fin 2 at i
    fin_cases i
    · exact (keeperArms run).symm
    · cases b <;> rfl
  · intro j; cases b <;> rfl
  · cases b <;> rfl
  · cases b <;> rfl
  · rw [predecessor run b]; rfl

theorem restore (C : NNReal) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (b : Bool) :
    InClass C gTwo (returned b y) = InClass C gTwo (room101 (previous102 b) y) ∧
    satisfies C hr (returned b y) := by
  have prof := (ReturnTest.agree_gives_same_profile C _ _ (sameReadings run b).1).trans
    (CornerScalar.profile C zeroGain (by decide) _)
  have clsEq : Seeker.Return.cls C (returned b y) =
      Seeker.Return.cls C (room101 (previous102 b) y) := Quot.sound prof
  exact ⟨prof,fun t h => by rw [clsEq]; exact Seeker.Home100.taskOnFlight C hr run _ t h⟩

theorem costs (b a d : Bool) :
    charge (history b a d) = keys ∧ charge (continueFlight b) = keys := by
  have wireKeys (l : Bool) : charge (stamp l) ⊆ keys := by
    change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators (wire l))) ∪ ∅ ⊆ keys
    rw [Finset.union_empty]
    exact Seeker.Dispatch.wireCost _
  have gateKeys (i : Bool) : charge (Word.single (gate i)) ⊆ keys := by
    cases i
    · exact Finset.empty_subset _
    · have old : keptFrag gTwo gTwo gTwo (writer site) ∪ charge (pKeepTwo site).val.2 = keys :=
        bill_at_every_phase 0 site
      change keptFrag gTwo gTwo gTwo (writer site) ∪ ∅ ⊆ keys
      rw [Finset.union_empty,←old]
      exact Finset.subset_union_left
  have strideKeys : charge stride ⊆ keys := by
    rw [stride,charge_append,(lapRuns91 (occTwo site) (occTwo site)).2,Finset.empty_union]
    exact wireKeys _
  have outwardKeys : charge (outward b) ⊆ keys := by
    cases b <;> simp [outward,charge_append,Finset.union_subset_iff,wireKeys,strideKeys]
  have hb : back a d = (Word.single (gate a)).append
      (stride.append ((Word.single (gate d)).append (stamp true))) := rfl
  change charge (Seeker.Coupling.trial.append ((outward b).append (back a d))) = keys ∧
    charge (Seeker.Coupling.trial.append ((outward b).append (stride.append (stamp true)))) = keys
  rw [hb]
  simp only [charge_append,Seeker.Coupling.cost.2.1,Finset.union_eq_left,Finset.union_subset_iff]
  exact ⟨⟨outwardKeys,gateKeys _,strideKeys,gateKeys _,wireKeys _⟩,outwardKeys,strideKeys,wireKeys _⟩

theorem pathAdmission (C : NNReal) (hc : 1 ≤ C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (b a d : Bool) :
    InClass C gTwo x ⟨gTwo,history b a d⟩ ↔ a = b ∧ d = !b := by
  constructor
  · rintro ⟨⟨z,exec⟩,_⟩
    obtain ⟨ha,hd,_⟩ := onlyPath run b a d exec
    exact ⟨ha,hd⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨⟨_,throughBoth run _⟩,?_⟩
    change calibration gTwo (charge (history _ _ _)) ≤ cap C gTwo
    rw [(costs _ _ _).1]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

end Seeker.Offer115
