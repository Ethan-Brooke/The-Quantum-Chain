/-
APF Foundation Ledger — private research, Seeker 231
name: APFSeeker_one_original_word_supplies_four_independent_orientation_checks_at_the_same_price
title: The full original three-key receiver history verifies four determining arrays on one trial
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 565, JointSheets, Seeker 132, 222 and 230A.
statement: The full original three-key receiver history verifies four determining arrays on one trial.
note: Private research. Supplied receiver where applicable. No general selection of the physical reading or count change.
-/
import Theorems.Thm_APFSeeker_two_sign_reversals_and_one_quarter_response_test_both_turn_laws
import Theorems.Thm_APFSeeker_the_last_two_array_checks_follow_the_first_two_without_another_service

set_option autoImplicit false

namespace Seeker.Test231

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222

theorem fullAdmission (C : NNReal) (x z : Room) (w : Word Fr gTwo gTwo)
    (P : Prop) (fits : calibration gTwo keys ≤ cap C gTwo) (paid : charge w = keys)
    (path : ∀ v, Executes step w x v ↔ P ∧ v = z) :
    InClass C gTwo x ⟨gTwo,w⟩ ↔ P := by
  constructor
  · rintro ⟨⟨v,run⟩,_⟩
    exact ((path v).mp run).1
  · intro a
    refine ⟨⟨z,(path z).mpr ⟨a,rfl⟩⟩,?_⟩
    change calibration gTwo (charge w) ≤ cap C gTwo
    rw [paid]
    exact fits

theorem classifyLast (C : NNReal) (x s : Room) (A B : JointM)
    (pre : Executes step (compareWord A B) x (finish A B s))
    (ok : InClass C gTwo x ⟨gTwo,compareWord A B⟩)
    (ht : ∀ i, held (context89 (nextCut A B s).2 i))
    (et : joint (nextCut A B s).2 = knockSecond B)
    (pay : charge (compareWord A B) = keys) (L M : JointM) :
    InClass C gTwo x ⟨gTwo,fourWord A B L M⟩ ↔ L = knockSecond B ∧ M = twice L := by
  have price := ok.2
  change calibration gTwo (charge (compareWord A B)) ≤ cap C gTwo at price
  rw [pay] at price
  exact fullAdmission C x (lastCut A B L M s) (fourWord A B L M)
    (L = knockSecond B ∧ M = twice L) price (fourCost A B L M pay).1
    (fun v => (lastIff A B L M x s v pre ht et).trans and_assoc.symm)

theorem futureAt (C : NNReal) (x z : Room) (w : Word Fr gTwo gTwo)
    (run : Executes step w x z) (costEq : charge w = keys) :
    ∀ {r : Ctx} (u : Word Fr gTwo r),
      InClass C gTwo x ⟨r,w.append u⟩ ↔
      (∃ v, Executes step u z v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  intro r u
  rw [Close124.fitsAfter C _ run,costEq]

theorem certificate (s y t z : Room)
    (ey : joint y.2 = twice (joint s.2))
    (et : joint t.2 = knockSecond (twice (joint s.2)))
    (ez : joint z.2 = twice (knockSecond (twice (joint s.2)))) :
    ∀ R : JointM →+ GaussianInt,
      ((∀ D, R (knockFirst D) = R (knockSecond D)) ↔
        R (joint y.2) = -R (joint s.2) ∧ R (joint z.2) = -R (joint t.2)) ∧
      (((∀ D, R (knockFirst D) = ⟨0,1⟩ * R D) ∧
        (∀ D, R (knockSecond D) = ⟨0,1⟩ * R D)) ↔
        R (joint y.2) = -R (joint s.2) ∧ R (joint z.2) = -R (joint t.2) ∧
        R (joint z.2) = ⟨0,1⟩ * R (joint s.2)) := by
  intro R
  rw [ey,et,ez]
  exact ⟨share s.2 R,bothTurns s.2 R⟩

theorem exactEnd (C : NNReal) (w : Word Fr gTwo gTwo) (x z : Room) (u v : Prop)
    (imp : Executes step w x z ↔ u ∧ v ∧ z = z)
    (a : u) (b : v) (price : charge w = keys) :
    Executes step w x z ∧
    ∀ {r : Ctx} (l : Word Fr gTwo r),
      InClass C gTwo x ⟨r,w.append l⟩ ↔
      (∃ j, Executes step l z j) ∧ calibration gTwo (keys ∪ charge l) ≤ cap C gTwo := by
  have run := imp.mpr ⟨a,b,rfl⟩
  exact ⟨run,@futureAt C x z w run price⟩

theorem secondHalf (C : NNReal) (hr : Respects C) (x s : Room)
    (e : Executes step (compareWord (joint s.2) (twice (joint s.2))) x
      (finish (joint s.2) (twice (joint s.2)) s))
    (ok : InClass C gTwo x ⟨gTwo,compareWord (joint s.2) (twice (joint s.2))⟩)
    (ty : satisfies C hr (finish (joint s.2) (twice (joint s.2)) s))
    (hy : ∀ i, held (context89 (finish (joint s.2) (twice (joint s.2)) s).2 i))
    (ey : joint (finish (joint s.2) (twice (joint s.2)) s).2 = twice (joint s.2))
    (pay : charge (compareWord (joint s.2) (twice (joint s.2))) = keys) :
    let A := joint s.2
    let B := twice A
    let third := knockSecond B
    let V := twice third
    let y := finish A B s
    let t := nextCut A B s
    let z := lastCut A B third V s
    Executes step (nativeWord 1) y t ∧ satisfies C hr t ∧ (∀ i, held (context89 t.2 i)) ∧
    (∀ L M, InClass C gTwo x ⟨gTwo,fourWord A B L M⟩ ↔ L = third ∧ M = twice L) ∧
    Executes step (fourWord A B third V) x z ∧ InClass C gTwo x ⟨gTwo,fourWord A B third V⟩ ∧
    satisfies C hr (checked third t) ∧ satisfies C hr (middle third t) ∧
    satisfies C hr (turned third t) ∧ satisfies C hr z ∧ (∀ i, held (context89 z.2 i)) ∧
    z.1 = s.1 ∧ joint y.2 = B ∧ joint t.2 = third ∧ joint z.2 = V ∧
    (∀ R : JointM →+ GaussianInt,
      ((∀ D, R (knockFirst D) = R (knockSecond D)) ↔
        R (joint y.2) = -R A ∧ R (joint z.2) = -R (joint t.2)) ∧
      (((∀ D, R (knockFirst D) = ⟨0,1⟩ * R D) ∧
        (∀ D, R (knockSecond D) = ⟨0,1⟩ * R D)) ↔
        R (joint y.2) = -R A ∧ R (joint z.2) = -R (joint t.2) ∧
        R (joint z.2) = ⟨0,1⟩ * R A)) ∧
    charge (fourWord A B third V) = keys ∧ (∀ ε, bill86 ε (fourWord A B third V) = 3 * ε) ∧
    ∀ {r : Ctx} (u : Word Fr gTwo r),
      InClass C gTwo x ⟨r,(fourWord A B third V).append u⟩ ↔
      (∃ v, Executes step u z v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  intro A B third V y t z
  let h := transfer C hr A B s ty hy ey
  let k := taskThrough C hr t third V h.1 h.2.1 h.2.2.symm rfl
  let a := classifyLast C x s A B e ok h.2.1 h.2.2 pay
  let costs := fourCost A B third V pay
  have ev := exactEnd C (fourWord A B third V) x z (third = knockSecond B) (V = twice third)
    (lastIff A B third V x s z e h.2.1 h.2.2) rfl rfl costs.1
  exact ⟨nativeRuns 1 y,h.1,h.2.1,a,ev.1,(a third V).mpr ⟨rfl,rfl⟩,k.1,k.2.1,k.2.2.1,
    k.2.2.2.1,k.2.2.2.2.2.1,rfl,ey,h.2.2,k.2.2.2.2.2.2,
    certificate s y t z ey h.2.2 k.2.2.2.2.2.2,costs.1,costs.2,
    ev.2⟩

/-- One prescribed history for both initial bits and every reading tested in the conclusion. -/
theorem namedFour (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := start site b named83
    let s := afterService89 named83
    let A := joint s.2
    let B := twice A
    let third := knockSecond B
    let V := twice third
    let y := finish A B s
    let t := nextCut A B s
    let z := lastCut A B third V s
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ InClass C gTwo x sameWord.val ∧
    Executes step Coupling.trial x (flatFinish named83) ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
    satisfies C hr (flatFinish named83) ∧
    Executes step Load084.sweep84 (flatFinish named83) s ∧ charge Load084.sweep84 = ∅ ∧
    Executes step serveThenSettle89 x s ∧ InClass C gTwo x ⟨gTwo,serveThenSettle89⟩ ∧
    satisfies C hr s ∧ (∀ i, held (context89 s.2 i)) ∧
    (∀ L M, InClass C gTwo x ⟨gTwo,compareWord L M⟩ ↔ L = A ∧ M = twice L) ∧
    Executes step (compareWord A B) x y ∧ InClass C gTwo x ⟨gTwo,compareWord A B⟩ ∧
    satisfies C hr (checked A s) ∧ satisfies C hr (middle A s) ∧
    satisfies C hr (turned A s) ∧ satisfies C hr y ∧ (∀ i, held (context89 y.2 i)) ∧
    Executes step (nativeWord 1) y t ∧ satisfies C hr t ∧ (∀ i, held (context89 t.2 i)) ∧
    (∀ L M, InClass C gTwo x ⟨gTwo,fourWord A B L M⟩ ↔ L = third ∧ M = twice L) ∧
    Executes step (fourWord A B third V) x z ∧ InClass C gTwo x ⟨gTwo,fourWord A B third V⟩ ∧
    satisfies C hr (checked third t) ∧ satisfies C hr (middle third t) ∧
    satisfies C hr (turned third t) ∧ satisfies C hr z ∧ (∀ i, held (context89 z.2 i)) ∧
    z.1 = s.1 ∧ joint y.2 = B ∧ joint t.2 = third ∧ joint z.2 = V ∧
    (∀ R : JointM →+ GaussianInt,
      ((∀ D, R (knockFirst D) = R (knockSecond D)) ↔
        R (joint y.2) = -R A ∧ R (joint z.2) = -R (joint t.2)) ∧
      (((∀ D, R (knockFirst D) = ⟨0,1⟩ * R D) ∧
        (∀ D, R (knockSecond D) = ⟨0,1⟩ * R D)) ↔
        R (joint y.2) = -R A ∧ R (joint z.2) = -R (joint t.2) ∧
        R (joint z.2) = ⟨0,1⟩ * R A)) ∧
    charge (fourWord A B third V) = keys ∧ (∀ ε, bill86 ε (fourWord A B third V) = 3 * ε) ∧
    ∀ {r : Ctx} (u : Word Fr gTwo r),
      InClass C gTwo x ⟨r,(fourWord A B third V).append u⟩ ↔
      (∃ v, Executes step u z v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  intro x s A B third V y t z
  obtain ⟨owner,mem,word,ad,run,write,carrier,keep,full,sweep,free,pre,eligible,task,h,
    classify,e,ok,p,q,r,ty,_,hy,ey,_,_,_,_,_,_,_,pay,_,_⟩ := named C hc hr b
  exact ⟨owner,mem,word,ad,run,write,carrier,keep,full,sweep,free,pre,eligible,task,h,
    classify,e,ok,p,q,r,ty,hy,secondHalf C hr x s e ok ty hy ey pay⟩

end Seeker.Test231
