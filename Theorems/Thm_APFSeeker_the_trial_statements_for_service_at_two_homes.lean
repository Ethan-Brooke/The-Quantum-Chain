/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 145
name: APFSeeker_the_trial_statements_for_service_at_two_homes
title: Trial in the service at two homes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 145, Trial145.lean and its original source and build records.
statement: Establishes trial results for service at two homes, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheTrialForServiceAtTwoHomes

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.TicksBeforePair (site)

open APFOccupant.TwoOccupants (Joint knockA knockB knocks_square_to_minus_and_commute)

open Seeker.Dispatch (Room keys)

open Seeker.Match128 (finished)

open Seeker.Pair083 (named83)

open Seeker.Probe131 (returned)

open Seeker.FieldLap130 (afterLap lap)

open Seeker.Return (satisfies settled)

open Seeker.OwnerTest141

namespace Seeker.Owner145

private theorem lapCong (arm : Bool) (s t : Room) (h : s.1 = t.1) :
    (afterLap arm s).1 = (afterLap arm t).1 := by
  rcases s with ⟨g,m⟩
  rcases t with ⟨g',m'⟩
  change g = g' at h
  subst g'
  cases arm <;> rfl

theorem sameGrid (b a d : Bool) : (cut b a d).1 = (returned b a d).1 := by
  exact lapCong d _ _ (lapCong a _ _ (HeldReadings131.heldOnField b named83).1)

private theorem lapMemory (arm : Bool) (r : Room) : (afterLap arm r).2 = r.2 := by
  cases arm <;> rfl

theorem source (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b a d : Bool) :
    let x := FirstPairRecord.start site b named83
    let y := cut b a d
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    Derivation.sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Derivation.sameWord.val.2 (Match128.prepared b named83) (finished b named83) ∧
    InClass C gTwo (Match128.prepared b named83) Derivation.sameWord.val ∧
    Executes step (route a d) x y ∧ satisfies C hr y ∧
    (∀ i, APFPaper5.K1.SideAndRing.held (Domain089.context89 y.2 i)) ∧
    charge (route a d) = insert Match128.key keys ∧ (∀ ε, Price086.bill86 ε (route a d) = 4*ε) ∧
    (InClass C gTwo x ⟨gTwo,route a d⟩ ↔ 4 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,(route a d).append u⟩ ↔
        (∃ t, Executes step u y t) ∧ calibration gTwo (insert Match128.key keys ∪ charge u) ≤ cap C gTwo) := by
  intro x y
  obtain ⟨o,id,service,ad,_,_,ran,good,held,_,paid,_,_,_⟩ := HeldReadings131.namedMove C hc hr b a
  have run : Executes step (route a d) x y :=
    (executes_append step _ _ _ _).2 ⟨_,ran,FieldLap130.run d _⟩
  have total : charge (route a d) = insert Match128.key keys := by
    unfold route
    rw [charge_append,FieldLap130.cost,Finset.union_empty,paid]
  have size : calibration gTwo (charge (route a d)) = 4 := by
    rw [total,← Run128.chargeAll]; exact Run128.sizeAll
  refine ⟨o,id,service,ad,run,FieldLap130.task C hr d _ good,?_,total,?_,?_,?_⟩
  · change ∀ i, APFPaper5.K1.SideAndRing.held
        (Domain089.context89 (afterLap d (afterLap a (settled (finished b named83)))).2 i)
    rw [lapMemory d (afterLap a (settled (finished b named83)))]
    exact held
  · intro ε
    change ε * calibration gTwo (charge (route a d)) = _
    rw [size,mul_comm]
  · change ((∃ t, Executes step (route a d) x t) ∧ calibration gTwo (charge (route a d)) ≤ _) ↔ _
    rw [size]
    exact and_iff_right ⟨_,run⟩
  · intro j u
    rw [← total]
    exact Close124.fitsAfter C _ run u

theorem homeGate (b a d : Bool) : runs (writer site) (cut b a d) ↔ a = d := by
  change TwoWaysGrid.gainPair false ((cut b a d).1.2 site site) ≠ _ ↔ _
  rw [sameGrid]
  exact HomeProbe131.gate b a d

private theorem homeCharge (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b a d : Bool) :
    charge (homeWord a d) = insert Match128.key keys := by
  obtain ⟨_,_,_,_,_,_,_,paid,_⟩ := source C hc hr b a d
  rw [homeWord,charge_append,show charge (writeServe site) = keys from bill_at_every_phase 0 site,paid]
  exact Finset.union_eq_left.mpr (Finset.subset_insert _ _)

theorem homeAdmission (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b a d : Bool) :
    InClass C gTwo (FirstPairRecord.start site b named83) ⟨gTwo,homeWord a d⟩ ↔
      a = d ∧ 4 ≤ cap C gTwo := by
  obtain ⟨_,_,_,_,_,_,_,paid,_,_,next⟩ := source C hc hr b a d
  rw [homeWord,next,show charge (writeServe site) = keys from bill_at_every_phase 0 site,
    Finset.union_eq_left.mpr (Finset.subset_insert _ _),← Run128.chargeAll,Run128.sizeAll]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨_,_,h,_⟩
    exact (homeGate b a d).mp h.1
  · intro e
    exact ⟨_,((FullLinkedService.service_iff C hc hr _).mpr ((homeGate b a d).mpr e)).2.2.1⟩

theorem homeFinish (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b a : Bool) :
    let x := FirstPairRecord.start site b named83
    let z := ServingMotion.finish (act (writer site) (cut b a a))
    let w := homeWord a a
    Executes step w x z ∧ satisfies C hr z ∧ charge w = insert Match128.key keys ∧
      (∀ ε, Price086.bill86 ε w = 4*ε) ∧
      (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,w.append u⟩ ↔
        (∃ v, Executes step u z v) ∧ calibration gTwo (insert Match128.key keys ∪ charge u) ≤ cap C gTwo) := by
  intro x z w
  obtain ⟨_,_,_,_,ran,_⟩ := source C hc hr b a a
  have served := (FullLinkedService.service_iff C hc hr _).mpr ((homeGate b a a).mpr rfl)
  have whole : Executes step w x z := (executes_append step _ _ _ _).2 ⟨_,ran,served.2.2.1⟩
  have pay := homeCharge C hc hr b a a
  refine ⟨whole,served.2.2.2.2.2.1,pay,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge (homeWord a a)) = _
    rw [pay,← Run128.chargeAll,Run128.sizeAll,mul_comm]
  · intro j u
    rw [← pay]
    exact Close124.fitsAfter C w whole u

private theorem mixedClosed (b : Bool) : ¬ TwoWaysGrid.openAt true dest true (cut b true false).1.2 := by
  rw [sameGrid]
  rintro ⟨q,found⟩
  have ran := (executes_append step (lap true) (lap false) (finished b named83) (returned b true false)).2
    ⟨_,FieldLap130.run true _,FieldLap130.run false _⟩
  have limited := Travel131.propagated true _ ran 0 (Travel131.atSource b true named83)
  have zero := limited dest q (by change (3 : ℤ) < 6; decide)
  change TwoWays.firstOpen true ((returned b true false).1.2 dest q) at found
  rw [zero] at found
  exact found rfl

theorem mixedFar (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    ¬ InClass C gTwo (FirstPairRecord.start site b named83) ⟨gTwo,farWord true false⟩ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,next⟩ := source C hc hr b true false
  intro h
  obtain ⟨⟨endRoom,ran⟩,_⟩ := (next probe).mp h
  exact mixedClosed b ((runIff _ endRoom).mp ran).1

end Seeker.Owner145
