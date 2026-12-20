/-
APF Foundation Ledger — private research, Seeker 231
name: APFSeeker_the_two_raw_offers_test_the_orientation_on_the_original_trial
title: The original admitted three-address trial tests both raw arrays and supplies an exact orientation criterion
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 565, JointSheets, Seeker 132, 222 and 230A.
statement: The original admitted three-address trial tests both raw arrays and supplies an exact orientation criterion.
note: Private research. Supplied receiver where applicable. No general selection of the physical reading or count change.
-/
import Theorems.Thm_APFSeeker_the_double_knock_reverses_one_reading_and_fixes_the_other_on_the_same_raw_pair
import Theorems.Thm_APFSeeker_the_original_served_receiver_checks_the_raw_joint_on_both_sides_of_the_double_knock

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

theorem offered (C : NNReal) (x s : Room) (A B : JointM)
    (pre : Executes step serveThenSettle89 x s)
    (eligible : InClass C gTwo x ⟨gTwo,serveThenSettle89⟩)
    (price : charge serveThenSettle89 = keys) (h : ∀ i, held (context89 s.2 i)) :
    InClass C gTwo x ⟨gTwo,compareWord A B⟩ ↔ A = joint s.2 ∧ B = twice A := by
  constructor
  · rintro ⟨⟨v,run⟩,_⟩
    obtain ⟨a,b,_⟩ := (pathIff A B x s v pre h).mp run
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    refine ⟨⟨_,(pathIff A B x s (finish A B s) pre h).mpr ⟨a,b,rfl⟩⟩,?_⟩
    change calibration gTwo (charge (compareWord A B)) ≤ cap C gTwo
    rw [(cost A B price).1,← price]
    exact eligible.2

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := start site b named83
    let s := afterService89 named83
    let A := joint s.2
    let B := twice A
    let z := finish A B s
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
    (∀ third V, InClass C gTwo x ⟨gTwo,compareWord third V⟩ ↔ third = A ∧ V = twice third) ∧
    Executes step (compareWord A B) x z ∧ InClass C gTwo x ⟨gTwo,compareWord A B⟩ ∧
    satisfies C hr (checked A s) ∧ satisfies C hr (middle A s) ∧
    satisfies C hr (turned A s) ∧ satisfies C hr z ∧ z.1 = s.1 ∧
    (∀ i, held (context89 z.2 i)) ∧ joint z.2 = B ∧
    productReading A ≠ 0 ∧ conjReading A ≠ 0 ∧ B ≠ A ∧ B ≠ -A ∧
    productReading B = -productReading A ∧ conjReading B = conjReading A ∧
    (∀ R : JointM →+ GaussianInt, (∀ D, R (knockFirst D) = ⟨0,1⟩ * R D) →
      (R (joint z.2) = -R A ↔ ∀ D, R (knockSecond D) = ⟨0,1⟩ * R D)) ∧
    charge (compareWord A B) = keys ∧ (∀ ε, bill86 ε (compareWord A B) = 3 * ε) ∧
    ∀ {t : Ctx} (u : Word Fr gTwo t),
      InClass C gTwo x ⟨t,(compareWord A B).append u⟩ ↔
      (∃ v, Executes step u z v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  intro x s A B z
  obtain ⟨owner,mem,word,ad,run,_,_,write,_,carrier,keep,full,sweep,free,
    pre,eligible,price,_,task,_,h⟩ := Domain089.namedFirst89 C hc hr b
  have classify (third V : JointM) := offered C x s third V pre eligible price h
  have e := (pathIff A B x s z pre h).mpr ⟨rfl,rfl,rfl⟩
  obtain ⟨p,q,r,t,grid,hz,eq⟩ := taskThrough C hr s A B task h rfl rfl
  obtain ⟨live,other,changed,mixed⟩ := bothLive s.2
  obtain ⟨neg,fixed⟩ := twoComponents A
  obtain ⟨pay,bill⟩ := cost A B price
  refine ⟨owner,mem,word,ad,run,write,carrier,keep,full,sweep,free,pre,eligible,task,h,
    classify,e,(classify A B).mpr ⟨rfl,rfl⟩,p,q,r,t,grid,hz,eq,live,other,changed,
    mixed,neg,fixed,?_,pay,bill,?_⟩
  · intro R first
    change joint z.2 = B at eq
    rw [eq]
    exact atPair s.2 R first
  · intro t u
    rw [Close124.fitsAfter C _ e,pay]

/-- An unchanged or uniformly negated prediction cannot replace the second raw offer. -/
theorem controls (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := start site b named83
    let s := afterService89 named83
    let A := joint s.2
    ¬ InClass C gTwo x ⟨gTwo,compareWord A A⟩ ∧
    ¬ InClass C gTwo x ⟨gTwo,compareWord A (-A)⟩ := by
  intro x s A
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,classify,_⟩ := named C hc hr b
  obtain ⟨_,_,d,e⟩ := bothLive s.2
  exact ⟨fun a => d ((classify _ _).mp a).2.symm,fun a => e ((classify _ _).mp a).2.symm⟩

end Seeker.Test231
