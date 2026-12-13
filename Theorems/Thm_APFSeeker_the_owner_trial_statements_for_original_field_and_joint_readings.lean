/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_the_owner_trial_statements_for_original_field_and_joint_readings
title: Owner trial in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, OwnerTrial141.lean and its original source and build records.
statement: A single admission question about this complete priced word separates the two arms. The candidate source is any integer joint; only its two knock-square endpoints enter.
-/
import Definitions.Def_APFSeeker_TheOwnerTrialForOriginalFieldAndJointReadings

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

namespace Seeker.OwnerTrial141

private theorem lapCong (arm : Bool) (s t : Room) (h : s.1 = t.1) :
    (afterLap arm s).1 = (afterLap arm t).1 := by
  rcases s with ⟨g,m⟩
  rcases t with ⟨g',m'⟩
  change g = g' at h
  subst g'
  cases arm <;> rfl

theorem sameGrid (b arm : Bool) : (cut b arm).1 = (returned b arm arm).1 := by
  exact lapCong arm _ _ (lapCong arm _ _ (HeldReadings131.heldOnField b named83).1)

private theorem lapMemory (arm : Bool) (r : Room) : (afterLap arm r).2 = r.2 := by
  cases arm <;> rfl

theorem accepts (b arm : Bool) :
    (∃ t, Executes step probe (cut b arm) t) ↔ arm = true := by
  have both : TwoWaysGrid.openAt true dest true (cut b arm).1.2 ↔
      TwoWaysGrid.openAt true dest true (returned b arm arm).1.2 := by rw [sameGrid]
  refine Iff.trans ?_ (readIff b arm)
  constructor <;> rintro ⟨t,ht⟩
  · exact ⟨_,(runIff _ _).2 ⟨both.mp ((runIff _ _).1 ht).1,rfl⟩⟩
  · exact ⟨_,(runIff _ _).2 ⟨both.mpr ((runIff _ _).1 ht).1,rfl⟩⟩

theorem source (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b arm : Bool) :
    let x := FirstPairRecord.start site b named83
    let y := cut b arm
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    Derivation.sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Derivation.sameWord.val.2 (Match128.prepared b named83) (finished b named83) ∧
    InClass C gTwo (Match128.prepared b named83) Derivation.sameWord.val ∧
    Executes step (route arm) x y ∧ satisfies C hr y ∧
    (∀ i, APFPaper5.K1.SideAndRing.held (Domain089.context89 y.2 i)) ∧
    charge (route arm) = insert Match128.key keys ∧ (∀ ε, Price086.bill86 ε (route arm) = 4*ε) ∧
    (InClass C gTwo x ⟨gTwo,route arm⟩ ↔ 4 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,(route arm).append u⟩ ↔
        (∃ t, Executes step u y t) ∧ calibration gTwo (insert Match128.key keys ∪ charge u) ≤ cap C gTwo) := by
  intro x y
  obtain ⟨o,id,service,ad,_,_,ran,good,held,_,paid,_,_,_⟩ := HeldReadings131.namedMove C hc hr b arm
  have run : Executes step (route arm) x y :=
    (executes_append step _ _ _ _).2 ⟨_,ran,FieldLap130.run arm _⟩
  have total : charge (route arm) = insert Match128.key keys := by
    unfold route
    rw [charge_append,FieldLap130.cost,Finset.union_empty,paid]
  have size : calibration gTwo (charge (route arm)) = 4 := by
    rw [total,← Run128.chargeAll]; exact Run128.sizeAll
  refine ⟨o,id,service,ad,run,FieldLap130.task C hr arm _ good,?_,total,?_,?_,?_⟩
  · change ∀ i, APFPaper5.K1.SideAndRing.held
        (Domain089.context89 (afterLap arm (afterLap arm (settled (finished b named83)))).2 i)
    rw [lapMemory arm (afterLap arm (settled (finished b named83)))]
    exact held
  · intro ε
    change ε * calibration gTwo (charge (route arm)) = _
    rw [size,mul_comm]
  · change ((∃ t, Executes step (route arm) x t) ∧ calibration gTwo (charge (route arm)) ≤ _) ↔ _
    rw [size]
    exact and_iff_right ⟨_,run⟩
  · intro j u
    rw [← total]
    exact Close124.fitsAfter C _ run u

theorem price : charge probe = {addr} := by
  simp [probe,addr,entry,charge,Word.single,keptByFragments,keptFrag,TiedGrid.kf,inlE]

theorem fresh : addr ∉ insert Match128.key keys := by
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  decide

theorem task (C : NNReal) (hr : Respects C) (s : Room) (h : satisfies C hr s) :
    satisfies C hr (finish s) := by
  intro t ht
  have ok := h t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  rcases Finset.mem_insert.mp hd with e | hm
  · subst d
    change Function.update s.1.1 entry true (TiedGrid.pairRec (0,0) site false) = true
    rw [Function.update_of_ne (by intro e; cases e)]
    exact ok
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
    exact ok

theorem newEntry (b arm : Bool) : (cut b arm).1.1 entry = false := by
  rw [sameGrid]
  cases arm <;> rfl

theorem native (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b arm : Bool) :
    let x := FirstPairRecord.start site b named83
    let y := cut b arm
    let z := finish y
    (InClass C gTwo x ⟨gTwo,history arm⟩ ↔ arm = true ∧ 5 ≤ cap C gTwo) ∧
    (y.1.1 entry = false) ∧
    (arm = true → Executes step (history arm) x z ∧ satisfies C hr z ∧ z.1.1 entry = true ∧
      charge (history arm) = insert addr (insert Match128.key keys) ∧
      (∀ ε, Price086.bill86 ε (history arm) = 5*ε) ∧
      (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,(history arm).append u⟩ ↔
        (∃ t, Executes step u z t) ∧
        calibration gTwo (insert addr (insert Match128.key keys) ∪ charge u) ≤ cap C gTwo)) := by
  intro x y z
  obtain ⟨_,_,_,_,ran,good,_,paid,_,_,next⟩ := source C hc hr b arm
  have unionEq : charge (history arm) = insert addr (insert Match128.key keys) := by
    rw [history,charge_append,price,paid,Finset.union_comm,Finset.singleton_union]
  have size : calibration gTwo (insert addr (insert Match128.key keys)) = 5 := by
    have four := Run128.sizeAll
    rw [Run128.chargeAll] at four
    change ((insert Match128.key keys).card : NNReal) = 4 at four
    change ((insert addr (insert Match128.key keys)).card : NNReal) = 5
    rw [Finset.card_insert_of_notMem fresh,Nat.cast_add,four]
    norm_num
  refine ⟨?_,newEntry b arm,?_⟩
  · change InClass C gTwo x ⟨gTwo,(route arm).append probe⟩ ↔ _
    rw [next,accepts b arm,price,Finset.union_comm,Finset.singleton_union,size]
  · intro h
    obtain ⟨r,hrun⟩ := (accepts b arm).2 h
    obtain ⟨_,rfl⟩ := (runIff _ _).1 hrun
    have complete : Executes step (history arm) x z := (executes_append step _ _ _ _).2 ⟨_,ran,hrun⟩
    have post : z.1.1 entry = true := by
      change Function.update y.1.1 entry true entry = true
      exact Function.update_self ..
    refine ⟨complete,task C hr y good,post,unionEq,?_,?_⟩
    · intro ε
      change ε * calibration gTwo (charge (history arm)) = _
      rw [unionEq,size,mul_comm]
    · intro j u
      rw [← unionEq]
      exact Close124.fitsAfter C _ complete u

/-- A single admission question about this complete priced word separates the two arms.
    The candidate source is any integer joint; only its two knock-square endpoints enter. -/
theorem noPaidAnswer (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (budget : 5 ≤ cap C gTwo)
    (b : Bool) (x : Joint) :
    ¬ ∃ predicts : Joint → Prop, ∀ arm : Bool,
      (predicts (if arm then knockA (knockA x) else knockB (knockB x)) ↔
        InClass C gTwo (FirstPairRecord.start site b named83) ⟨gTwo,history arm⟩) := by
  rintro ⟨predicts,h⟩
  obtain ⟨aa,bb,_⟩ := knocks_square_to_minus_and_commute x
  have positive := (h true).2 ((native C hc hr b true).1.mpr ⟨rfl,budget⟩)
  change predicts (knockA (knockA x)) at positive
  rw [aa,← bb] at positive
  exact Bool.noConfusion (((native C hc hr b false).1.mp ((h false).1 positive)).1)

end Seeker.OwnerTrial141
