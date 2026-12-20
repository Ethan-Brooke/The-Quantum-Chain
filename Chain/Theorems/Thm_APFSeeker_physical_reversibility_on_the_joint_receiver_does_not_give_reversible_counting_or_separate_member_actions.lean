/-
APF Foundation Ledger — private research, Seeker 307
name: APFSeeker_physical_reversibility_on_the_joint_receiver_does_not_give_reversible_counting_or_separate_member_actions
title: The fixed physical involution has no additive count or separate member explanation under the actual joint tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master a920f54, compact 097 and 305.
statement: The fixed physical involution has no additive count or separate member explanation under the actual joint tests. The specified receiver and observation concern the accepted 097 preparation. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_same_four_actual_members_admit_two_pairings_whose_new_readings_cannot_be_added_consistently
import Theorems.Thm_APFSeeker_the_contact_preserves_and_reflects_every_joint_class_at_the_paid_boundary

set_option autoImplicit false

namespace Seeker.Persistence307
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFOne.ReturnTest APFOne.TurnWriter
open APFMark.Inside (Wire twoModulators runWire sideAt)
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Five097 (packed97 bits97 raw97 read97)
open Seeker.Groups097 (family97 group97 sum97)
open Seeker.Kin097 (testedAt97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Trial150 (LocalWord)
open Seeker.Return304 (instruction push runOne)
open Seeker.Physical305
open Seeker.Original097 (joint97)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)

/-- A proposed answer has to name the original joint class with the same paid futures.
Even the forward implication suffices. Arbitrary recoding of the class names is excluded. -/
theorem forcedAnswer (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (e : Bool) (m : Memory)
    (answer : D → D → Quotient (UpToUnit 2))
    (ok : ∀ x y u v, (∀ (k : Ctx) (q : Word Fr gTwo k),
      InClass C gTwo (start site e m) ⟨k,(path x y).append q⟩ ↔
      InClass C gTwo (start site e m) ⟨k,(Chain097.history97 u v).append q⟩) →
      answer x y = joint97 u v) :
    ∀ x y, answer x y = targetJoint x y :=
  fun x y => ok x y (target x y).1 (target x y).2
    ((exactFuture C hc hr e m x y _ _).mpr rfl)

theorem result (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (e : Bool) (m : Memory) :
    let s := start site e m
    let fits := fun answer : D → D → Quotient (UpToUnit 2) =>
      ∀ x y u v, (∀ (k : Ctx) (q : Word Fr gTwo k),
        InClass C gTwo s ⟨k,(path x y).append q⟩ ↔
        InClass C gTwo s ⟨k,(Chain097.history97 u v).append q⟩) →
        answer x y = joint97 u v
    holdsOnOriginal hr pulse ∧ reversesOnOriginal C pulse pulse ∧
    (∀ x y, paid C hr s (path x y) (contact (finish x y)) ∧
      paid C hr s ((path x y).append pulse) (contact (contact (finish x y)))) ∧
    fits targetJoint ∧
    (¬ ∃ f : CtxN 2 → Vec 2, fits (fun x y => JtSum ((testedAt97 x y).map f))) ∧
    (¬ ∃ L : (WayN 2 → ℤ) → Vec 2, (∀ t u, L (t+u) = L t + L u) ∧
      fits (fun x y => JtSum [L (source x y)])) ∧
    (¬ ∃ L : (WayN 2 → ℤ) → (WayN 2 → ℤ), (∀ t u, L (t+u) = L t + L u) ∧
      fits (fun x y => JtSum [numN (L (source x y))])) := by
  intro s fits
  obtain ⟨h,inv,_⟩ := physical C hr
  refine ⟨h,inv,?_,?_,?_,?_,?_⟩
  · intro x y
    have stepPaid := (original C hc hr e m x y).2.2.2.2.2.2.1
    exact ⟨stepPaid,extend hc stepPaid⟩
  · exact fun x y u v => (exactFuture C hc hr e m x y u v).mp
  · rintro ⟨f,ok⟩
    exact noMembers f (forcedAnswer C hc hr e m _ ok)
  · rintro ⟨L,add,ok⟩
    exact noAdditive L add (forcedAnswer C hc hr e m _ ok a)
  · rintro ⟨L,add,ok⟩
    exact noCounts L add (forcedAnswer C hc hr e m _ ok a)

end Seeker.Persistence307
