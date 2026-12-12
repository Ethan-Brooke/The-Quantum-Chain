/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_the_named_original_service_supplies_both_unique_local_choices_and_keeps_the_full_continuation_bill
title: The fixed two-action rule at both visits on the named original trial
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, Seeker 111A item 3, original APFOne fragments.
status: Original supplied world, two instrumented depths, fixed pair of positive actions.
statement: The unchanged original protocol supplies the reference on either launch with arbitrary raw memory. Execution alone fixes the events of the two-action schedule. A separate full-service alternative remains available.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_keeper_can_bypass_the_return_and_the_paid_writer_distinguishes_the_two_finishes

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

/-- The relation on the left has no depth, phase, stored label or return instruction
as a parameter. Its domain here consists of the two instrumented cuts. -/
theorem fixedRelation {x y : Room} (run : Executes step sameWord.val.2 x y) (b : Bool) (z : Room) :
    (∃ a d, Executes step (back a d) (first b y) z) ↔ z = returned b y := by
  constructor
  · rintro ⟨a,d,h⟩
    exact (onlyPath run b a d ((executes_append step _ _ _ _).2 ⟨_,run,
      (executes_append step _ _ _ _).2 ⟨_,reachFirst b y,h⟩⟩)).2.2
  · rintro rfl
    refine ⟨b,!b,act (gate b) (first b y),⟨(firstOnly run b b).2 rfl,rfl⟩,?_⟩
    exact (executes_append step _ _ _ _).2 ⟨_,runStride _,
      act (gate (!b)) (middle b y),⟨(secondOnly run b (!b)).2 rfl,rfl⟩,runStamp true _⟩

/-- The raw mark at the control place acquires wrappers. Its old value remains
inside the form, but the new syntax is genuinely larger. -/
theorem rawControl (y : Room) (b : Bool) :
    let f := y.2.1 0
    (returned b y).2.1 0 =
      Form.beside marked (if b then f.cross.cross.cross.cross else f.cross.cross.cross) ∧
    (returned b y).2.1 0 ≠ f := by
  intro f
  have eq : (returned b y).2.1 0 =
      Form.beside marked (if b then f.cross.cross.cross.cross else f.cross.cross.cross) := by
    cases b <;> rfl
  refine ⟨eq,?_⟩
  rw [eq]
  intro e
  have h := congrArg sizeOf e
  cases b <;> simp at h <;> omega

/-- Even the next instrumented flight remains a permitted alternative. -/
theorem otherFlight (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (b : Bool) :
    let z := mark true (advance (first b y))
    Executes step (continueFlight b) x z ∧ InClass C gTwo x ⟨gTwo,continueFlight b⟩ ∧
    satisfies C hr z ∧ charge (continueFlight b) = keys ∧
    ∀ ε, bill86 ε (continueFlight b) = 3*ε := by
  intro z
  have go : Executes step (continueFlight b) x z :=
    (executes_append step _ _ _ _).2 ⟨_,run,(executes_append step _ _ _ _).2
      ⟨_,reachFirst b y,(executes_append step _ _ _ _).2 ⟨_,runStride _,runStamp true _⟩⟩⟩
  have price := (costs b b (!b)).2
  refine ⟨go,⟨⟨_,go⟩,?_⟩,?_,price,priced97 _ price⟩
  · change calibration gTwo (charge (continueFlight b)) ≤ cap C gTwo
    rw [price]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · let u := room101 (previous102 b+2) y
    have eq : ReturnTest.agrees z u := by
      refine ⟨?_,?_,fun _ => by cases b <;> rfl⟩
      · cases b <;> rfl
      · intro i
        change Fin 2 at i
        fin_cases i
        · exact (keeperArms run).symm
        · cases b <;> rfl
    have same : Seeker.Return.cls C z = Seeker.Return.cls C u :=
      Quot.sound (ReturnTest.agree_gives_same_profile C _ _ eq)
    intro t ht
    rw [same]
    exact Seeker.Home100.taskOnFlight C hr run _ t ht

/-- Named service, arbitrary memories, two instrumented depths. Protocol membership
belongs to sameWord. The longer path has its own execution and admission. -/
theorem named115 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side b : Bool)
    (m : Seeker.Contact.Memory) :
    let x := FirstPairRecord.start site side m
    let y := flatFinish m
    let z := returned b y
    let p := history b b (!b)
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧ Executes step sameWord.val.2 x y ∧ satisfies C hr y ∧
    Executes step (outward b) y (first b y) ∧
    (∀ a, runs (gate a) (first b y) ↔ a = b) ∧
    (∀ d, runs (gate d) (middle b y) ↔ d = !b) ∧
    (∀ a d, InClass C gTwo x ⟨gTwo,history b a d⟩ ↔ a = b ∧ d = !b) ∧
    Executes step p x z ∧ InClass C gTwo x ⟨gTwo,p⟩ ∧ satisfies C hr z ∧
    z.1 = (state zeroGain (room101 (previous102 b) y)).1 ∧
    z.1.1 = y.1.1 ∧ z.2.2 = y.2.2 ∧ z.2.1 1 = y.2.1 1 ∧
    z.2.1 0 ≠ y.2.1 0 ∧
    InClass C gTwo z = InClass C gTwo (room101 (previous102 b) y) ∧
    charge p = keys ∧ (∀ ε, bill86 ε p = 3*ε) ∧
    ∀ {t : APFOne.Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,p.append u⟩ ↔
      (∃ v, Executes step u z v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  intro x y z p
  obtain ⟨_,present,_,member,_,_,_,ad,exec,_,met⟩ := Seeker.Pair083.occupied83 C hc hr side m
  have run : Executes step sameWord.val.2 x y := exec
  have go := throughBoth run b
  have paid := (costs b b (!b)).1
  obtain ⟨prof,full⟩ := restore C hr run b
  obtain ⟨_,inside,one,book⟩ := sameReadings run b
  exact ⟨present,member,ad,run,met,reachFirst b y,firstOnly run b,secondOnly run b,
    pathAdmission C hc run b,go,(pathAdmission C hc run b b (!b)).2 ⟨rfl,rfl⟩,full,
    predecessor run b,book,inside,one,(rawControl y b).2,prof,paid,priced97 _ paid,
    fun u => Seeker.Ring109.suffixAfterThreeKeys C _ go paid u⟩

end Seeker.Offer115
