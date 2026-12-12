/-
APF research tree candidate, 2026-12-11
name: APFSeeker_the_addressed_probe_records_exactly_the_selected_lap_on_each_original_launch
title: Each native addressed probe records its own lap on the original full service history
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original native make and read, the signed weight-128 service, and the two factor-local flight words.
statement: Each addressed make and read from the reached room executes exactly on its matching lap. The successful five-address history records a fresh positive answer and serves the original family. The opposite test has a closed first guard.
-/
import Definitions.Def_APFSeeker_TheReciprocalAddressedProbeAfterEitherOriginalFieldLap
import Theorems.Thm_APFSeeker_the_original_served_joint_admits_both_local_field_laps_and_requires_two_product_terms

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFPaper6.TwoWaysGrid (tickFirst tickSecond onlyAtJ zeroJ openAt)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (keys Room)
open Seeker.Pair083 (named83)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Return (satisfies)
namespace Seeker.Probe131

theorem matching (b route : Bool) : openAt route corner true (after b route).1.2 := by
  cases route
  · refine ⟨site,?_⟩
    change TwoWays.secondOpen true (tickSecond 0 (tickSecond 2 (tickSecond 1
        (Match128.finished b named83).1.2)) site corner)
    rw [Match128.finishedField128]
    cases b <;> simp only [TwoWays.secondOpen,MarkWorld.SideOpen] <;> decide +kernel
  · refine ⟨site,?_⟩
    change TwoWays.firstOpen true (tickFirst 0 (tickFirst 2 (tickFirst 1
        (Match128.finished b named83).1.2)) corner site)
    rw [Match128.finishedField128]
    cases b <;> change _ ≠ _ <;> decide +kernel

theorem crossed (b route : Bool) : ¬ openAt (!route) corner true (after b route).1.2 := by
  let y := Match128.finished b named83
  let blank : Room := ((y.1.1, fun _ _ => zeroJ),y.2)
  have away : corner ≠ site := by decide
  cases route
  · rintro ⟨q,h⟩
    have empty : (after b false).1.2 corner q = zeroJ := by
      apply Eq.trans ((FieldLap130.oppositeCoordinate y blank corner q).2 ?_)
      · rfl
      · intro v
        change (Match128.finished b named83).1.2 corner v = zeroJ
        rw [Match128.finishedField128]
        simp [onlyAtJ,away]
    change TwoWays.firstOpen true ((after b false).1.2 corner q) at h
    rw [empty] at h
    exact h rfl
  · rintro ⟨p,h⟩
    have empty : (after b true).1.2 p corner = zeroJ := by
      apply Eq.trans ((FieldLap130.oppositeCoordinate y blank p corner).1 ?_)
      · rfl
      · intro v
        change (Match128.finished b named83).1.2 v corner = zeroJ
        rw [Match128.finishedField128]
        simp [onlyAtJ,away]
    change TwoWays.secondOpen true ((after b true).1.2 p corner) at h
    rw [empty] at h
    exact (by simp [TwoWays.secondOpen,MarkWorld.SideOpen,zeroJ] : ¬ TwoWays.secondOpen true zeroJ) h

theorem gateIff (b route probe : Bool) :
    openAt probe corner true (after b route).1.2 ↔ probe = route := by
  by_cases e : probe = route
  · subst probe
    exact iff_of_true (matching b route) rfl
  · exact iff_of_false (by
      have h : probe = !route := by cases probe <;> cases route <;> simp_all
      simpa only [h] using crossed b route) e

theorem runIff (way : Bool) (s t : Room) :
    Executes step (test way) s t ↔ openAt way corner true s.1.2 ∧ t = result way s := by
  constructor
  · rintro ⟨u,⟨gate,rfl⟩,v,⟨_,rfl⟩,rfl⟩
    exact ⟨gate,rfl⟩
  · rintro ⟨gate,rfl⟩
    have on : (result way s).1.1 (entry way) = true := Function.update_self ..
    exact ⟨_,⟨gate,rfl⟩,_,⟨on,rfl⟩,rfl⟩

theorem oldFresh (b route probe : Bool) : (after b route).1.1 (entry probe) = false := by
  have same := congrArg Prod.fst (FieldLap130.kept route (Match128.finished b named83))
  change (afterLap route (Match128.finished b named83)).1.1 (entry probe) = false
  rw [show (afterLap route (Match128.finished b named83)).1.1 = (Match128.finished b named83).1.1 from same]
  change Function.update (Function.update (fun _ => false) Match128.entry true) (pairKey site) true (entry probe) = false
  have a : entry probe ≠ pairKey site := by intro h; cases h
  have c : entry probe ≠ Match128.entry := by
    cases probe <;> decide
  simp only [Function.update_of_ne a,Function.update_of_ne c]

theorem price (probe : Bool) : charge (test probe) = {key probe} := by
  simp [test,key,entry,charge,Word.single,keptByFragments,keptFrag,TiedGrid.kf,inlE]

theorem fresh (probe : Bool) : key probe ∉ insert Match128.key keys := by
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  cases probe <;> decide

theorem task (C : NNReal) (hr : Respects C) (probe : Bool) (s : Room)
    (met : satisfies C hr s) : satisfies C hr (result probe s) := by
  intro t ht
  have ok := met t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  rcases Finset.mem_insert.mp hd with eq | ins
  · subst d
    change Function.update s.1.1 (entry probe) true (TiedGrid.pairRec (0,0) site false) = true
    rw [Function.update_of_ne (by intro eq; cases eq)]
    exact ok
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ins
    exact ok

theorem wholeCharge (route probe : Bool) :
    charge (history route probe) = insert (key probe) (insert Match128.key keys) := by
  rw [history,flightHistory,charge_append,price,charge_append,FieldLap130.cost,Finset.union_empty,
    Run128.chargeAll,Finset.union_comm,Finset.singleton_union]

theorem size (route probe : Bool) : calibration gTwo (charge (history route probe)) = 5 := by
  rw [wholeCharge]
  have four := Run128.sizeAll
  rw [Run128.chargeAll] at four
  change ((insert Match128.key keys).card : NNReal) = 4 at four
  change ((insert (key probe) (insert Match128.key keys)).card : NNReal) = 5
  rw [Finset.card_insert_of_notMem (fresh probe),Nat.cast_add,four]
  norm_num

theorem admissionIff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b route probe : Bool) :
    let x := FirstPairRecord.start site b named83
    InClass C gTwo x ⟨gTwo,history route probe⟩ ↔ probe = route ∧ 5 ≤ cap C gTwo := by
  intro x
  obtain ⟨_,_,_,_,_,ran,_,_,_,_,_⟩ := FieldLap130.named C hc hr b route
  have hpre : Executes step (flightHistory route) x (after b route) := ran
  change ((∃ y, Executes step (history route probe) x y) ∧
    calibration gTwo (charge (history route probe)) ≤ _) ↔ _
  rw [size]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨cut,hcut,hend⟩ := (executes_append step (flightHistory route) (test probe) x y).mp hy
    have e := (Pair083.reached83 _ hcut).symm.trans (Pair083.reached83 _ hpre)
    rw [e] at hend
    exact (gateIff b route probe).mp ((runIff probe _ _).mp hend).1
  · intro eq
    subst probe
    exact ⟨_,(executes_append step (flightHistory route) (test route) x _).mpr
      ⟨_,hpre,(runIff route _ _).mpr ⟨matching b route,rfl⟩⟩⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b route : Bool) :
    let x := FirstPairRecord.start site b named83
    let z := after b route
    let v := result route z
    let w := history route route
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    Derivation.sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Derivation.sameWord.val.2 (Match128.prepared b named83) (Match128.finished b named83) ∧
    InClass C gTwo (Match128.prepared b named83) Derivation.sameWord.val ∧
    Executes step (flightHistory route) x z ∧ satisfies C hr z ∧
    z.1.1 (entry route) = false ∧ Executes step (test route) z v ∧ v.1.1 (entry route) = true ∧
    Executes step w x v ∧ satisfies C hr v ∧
    charge w = insert (key route) (insert Match128.key keys) ∧
    (∀ ε,Price086.bill86 ε w = 5*ε) ∧ (InClass C gTwo x ⟨gTwo,w⟩ ↔ 5 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,w.append u⟩ ↔
      (∃ t, Executes step u v t) ∧ calibration gTwo (insert (key route) (insert Match128.key keys) ∪ charge u) ≤ cap C gTwo) := by
  intro x z v w
  obtain ⟨own,member,serve,ad,_,ran,met,_,_,_,_⟩ := FieldLap130.named C hc hr b route
  have hpre : Executes step (flightHistory route) x z := ran
  have check : Executes step (test route) z v := (runIff route _ _).mpr ⟨matching b route,rfl⟩
  have complete := (executes_append step (flightHistory route) (test route) x v).2 ⟨z,hpre,check⟩
  refine ⟨own,member,serve,ad,hpre,met,oldFresh b route route,check,Function.update_self ..,
    complete,task C hr route _ met,wholeCharge route route,?_,?_,?_⟩
  · intro ε
    change ε * APFOne.calibration gTwo (charge (history route route)) = _
    rw [size,mul_comm]
  · exact (admissionIff C hc hr b route route).trans (and_iff_right rfl)
  · intro j u
    rw [← wholeCharge route route]
    exact Close124.fitsAfter C w complete u

end Seeker.Probe131
