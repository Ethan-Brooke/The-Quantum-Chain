import LocalSeedControl
import SeedTransfer
import SignInputs
import Definitions.Def_APFB06_JointByTheTie

set_option autoImplicit false
set_option maxRecDepth 14000

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.SignRequirement (bare carried keeper)
open APFOne.SeedTransfer (prepared)

namespace APFOne.PrewriteUse

/-- The native opposed-pair projection at the writer's site, before any write. -/
def localPair (f : JField) := gainPair false (f site site)

private theorem action_congr {f g : JField} (same : localPair f = localPair g) :
    act (writer site) (prepared f) = act (writer site) (prepared g) := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · exact congrArg (onlyAtJ site site) same
  · rfl

/-- Equality of the projected local pair is necessary and sufficient for
equality of the entire guarded one-step relation, including refusal. -/
theorem same_first_step_iff (f g : JField) :
    (∀ z, step gTwo gTwo (writer site) (prepared f) z ↔
          step gTwo gTwo (writer site) (prepared g) z) ↔ localPair f = localPair g := by
  constructor
  · intro same
    by_cases zero : localPair f = zeroJ
    · by_contra different
      have live : localPair g ≠ zeroJ := fun eq => different (zero.trans eq.symm)
      have formed : step gTwo gTwo (writer site) (prepared g) (act (writer site) (prepared g)) :=
        ⟨live,rfl⟩
      exact ((same _).mpr formed).1 zero
    · have formed : step gTwo gTwo (writer site) (prepared f) (act (writer site) (prepared f)) :=
        ⟨zero,rfl⟩
      have other := (same _).mp formed
      exact congrArg (fun x : St gTwo => x.1.2 site site) other.2
  · intro same z
    change (localPair f ≠ zeroJ ∧ z = act (writer site) (prepared f)) ↔
      (localPair g ≠ zeroJ ∧ z = act (writer site) (prepared g))
    rw [same,action_congr same]

/-- Exact criterion for the first write into the named raw occupant. Off-site
fields and discarded components at the writer's site may vary arbitrarily. -/
theorem hits_named_iff (f : JField) :
    step gTwo gTwo (writer site) (prepared f) (occTwo site) ↔ localPair f = TwoWays.singlet := by
  constructor
  · intro form
    exact (congrArg (fun x : St gTwo => x.1.2 site site) form.2).symm
  · intro same
    have eq : localPair f = localPair (JointTicks.field true true true) := same
    exact ((same_first_step_iff _ _).mpr eq _).mpr (JointTicks.bare_serves_both 1 le_rfl true).1

/-- One and the same bare process satisfies every registered family that can
be required beside the whole original family at this bill. Every field with
the required local projection reaches the exact named first and final states. -/
theorem every_serviceable_family_at_the_same_write
    (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (S : Finset (SignRequirement.Task C hr)) (q : Pr gTwo)
    (full : q ∈ Retarget.joints C hr gTwo (carried C hr))
    (price : calibration gTwo (resource gTwo q.val) ≤ 3)
    (extra : q ∈ Retarget.joints C hr gTwo S) :
    S ⊆ carried C hr ∧ bare ∈ Retarget.joints C hr gTwo (carried C hr) ∧
    bare ∈ Retarget.joints C hr gTwo S ∧ resource gTwo bare.val = resource gTwo q.val ∧
    calibration gTwo (resource gTwo bare.val) = 3 ∧
    ∀ f : JField, localPair f = TwoWays.singlet →
      step gTwo gTwo (writer site) (prepared f) (occTwo site) ∧
      InClass C gTwo (prepared f) bare.val ∧
      Executes step (writeServe site) (prepared f) (ServingMotion.finish (occTwo site)) ∧
      ∀ t, t ∈ carried C hr ∨ t ∈ S → t.val (APFB01.physicalClass (InClass C gTwo)
        (ServingMotion.finish (occTwo site))) = true := by
  have records := SignRequirement.full_bill_fixes_records C hr q full price
  have sub := (SignRequirement.all_families C hr q records S).mp extra
  obtain ⟨holds,more,same,_⟩ := SignRequirement.no_family_requires_rejection C hc hr S q full price extra
  obtain ⟨_,_,_,readings,tariff⟩ := LocalSeedControl.bare_full_service C hc hr
  refine ⟨sub,holds,more,same,tariff,?_⟩
  intro f pair
  have formed := (hits_named_iff f).mpr pair
  refine ⟨formed,(write_serve_iff C hc 0 site _).mpr formed.1,
    ⟨_,formed,(ServingMotion.named_occupant_sides site).1⟩,?_⟩
  intro t ht
  exact readings t (ht.elim id (fun h => sub h))

/-- A budgeted continuation distinguishes the actual preparations even though
every registered B06 task agrees on them before the bare writer acts. -/
theorem physically_distinct_before_write (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    APFB01.physicalClass (InClass C gTwo) (JointTicks.start true) ≠
      APFB01.physicalClass (InClass C gTwo) LocalSeedControl.start ∧
    (∀ t : SignRequirement.Task C hr,
      t.val (APFB01.physicalClass (InClass C gTwo) (JointTicks.start true)) =
      t.val (APFB01.physicalClass (InClass C gTwo) LocalSeedControl.start)) ∧
    localPair (JointTicks.field true true true) = localPair (onlyAtJ site site TwoWays.singlet) := by
  have yes := SignInputs.admission_on_inputs C hc true
  have no : SignInputs.admissionBit C (APFB01.physicalClass (InClass C gTwo) LocalSeedControl.start) = false := by
    classical
    exact decide_eq_false (LocalSeedControl.balanced_unavailable C).2
  constructor
  · intro eq
    exact Bool.noConfusion (yes.symm.trans ((congrArg (SignInputs.admissionBit C) eq).trans no))
  · refine ⟨?_,rfl⟩
    intro t
    have same : SignInputs.listed (JointTicks.start true) = SignInputs.listed LocalSeedControl.start :=
      SignInputs.listed_of_books_and_marks rfl rfl
    exact congrFun same (Retarget.tasks C hr gTwo t)

/-- Even a proposed joint reading of any group of the existing B06 tasks
cannot recover the source distinction at the input if it reads only that group. -/
theorem joint_reading_agrees_before_write
    (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (S : Finset (SignRequirement.Task C hr))
    (q : APFB01.PhysicalState (InClass C gTwo) → Bool)
    (group : APFB06.ByTheTie.ReadsOnly (fun (t : SignRequirement.Task C hr) x => t.val x) S q) :
    q (APFB01.physicalClass (InClass C gTwo) (JointTicks.start true)) =
      q (APFB01.physicalClass (InClass C gTwo) LocalSeedControl.start) :=
  group _ _ (fun t _ => (physically_distinct_before_write C hc hr).2.1 t)

#print axioms joint_reading_agrees_before_write

#print axioms same_first_step_iff
#print axioms hits_named_iff
#print axioms every_serviceable_family_at_the_same_write
#print axioms physically_distinct_before_write
end APFOne.PrewriteUse
