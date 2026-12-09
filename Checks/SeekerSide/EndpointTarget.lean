import PositiveCell
import RemovalContract

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.SignRequirement (bare timed keeper carried)
namespace APFOne.EndpointTarget

noncomputable abbrev cls (C : NNReal) (x : St gTwo) :=
  APFB01.physicalClass (InClass C gTwo) x

/-- Positive satisfaction requires an actual endpoint, admission of this
complete word, and success of every member of the original carried family. -/
def Hits (C : NNReal) (hr : Respects C) (w : Word Fr gTwo gTwo) (x : St gTwo)
    (goal : APFB01.PhysicalState (InClass C gTwo) → Prop) : Prop :=
  InClass C gTwo x ⟨gTwo,w⟩ ∧ ∃ y, Executes step w x y ∧
    (∀ t ∈ carried C hr, t.val (cls C y) = true) ∧ goal (cls C y)

private theorem unique {a b : Ctx} (w : Word Fr a b) {x : St a} {y z : St b}
    (hy : Executes step w x y) (hz : Executes step w x z) : y = z := by
  induction w with
  | nil => exact hy.symm.trans hz
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,hy⟩ := hy
    obtain ⟨_,⟨_,rfl⟩,hz⟩ := hz
    exact ih hy hz

private theorem hits_iff (C : NNReal) (hr : Respects C) (w : Word Fr gTwo gTwo)
    (x y : St gTwo) (ok : InClass C gTwo x ⟨gTwo,w⟩) (ran : Executes step w x y)
    (full : ∀ t ∈ carried C hr, t.val (cls C y) = true)
    (goal : APFB01.PhysicalState (InClass C gTwo) → Prop) :
    Hits C hr w x goal ↔ goal (cls C y) := by
  constructor
  · rintro ⟨_,z,hz,_,yes⟩
    exact unique w hz ran ▸ yes
  · exact fun yes => ⟨ok,y,ran,full,yes⟩

/-- On the reinforcing, cancelling, and local-only trials the bare word
always terminates at the actual named raw finish. -/
theorem bare_goals (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (z : Option Bool) (goal : APFB01.PhysicalState (InClass C gTwo) → Prop) :
    Hits C hr (writeServe site) (PositiveCell.trial z) goal ↔
      goal (cls C (ServingMotion.finish (occTwo site))) := by
  obtain ⟨_,run,ad,full,_⟩ := LocalSeedControl.bare_full_service C hc hr
  cases z with
  | none => exact hits_iff C hr _ _ _ ad run full goal
  | some b =>
    obtain ⟨_,run',ad'⟩ := JointTicks.bare_serves_both C hc b
    exact hits_iff C hr _ _ _ ad' run' full goal

/-- The six-tick word reaches that same physical finish exactly on the
reinforcing trial. An absent endpoint cannot pass any positive target. -/
theorem six_tick_goals (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (z : Option Bool) (goal : APFB01.PhysicalState (InClass C gTwo) → Prop) :
    Hits C hr JointTicks.run (PositiveCell.trial z) goal ↔
      z = some true ∧ goal (cls C (ServingMotion.finish (occTwo site))) := by
  cases z with
  | none =>
    constructor
    · intro yes
      exact ((LocalSeedControl.balanced_unavailable C).2 yes.1).elim
    · rintro ⟨no,_⟩
      cases no
  | some b =>
    cases b with
    | false =>
      constructor
      · intro yes
        cases (JointTicks.sign_selects_service C hc false).mp yes.1
      · rintro ⟨no,_⟩
        cases no
    | true =>
      obtain ⟨ran,_,_,full,_⟩ := JointTicks.serves_all_on_selected_branch C hr
      have phys := (JointTicks.original_physical_occupant C).2.2.2
      have iff := hits_iff C hr JointTicks.run (JointTicks.start true) _
        ((JointTicks.sign_selects_service C hc true).mpr rfl) ran full goal
      simp only [PositiveCell.trial,true_and]
      simpa only [cls,phys] using iff

/-- Allow the endpoint target to depend even on the physical starting
preparation. Its attainable physical result on each trial for the timed word
is included in that for the bare word, both serving the original full task. -/
theorem positive_target_containment (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (target : APFB01.PhysicalState (InClass C gTwo) →
      APFB01.PhysicalState (InClass C gTwo) → Prop) (z : Option Bool) :
    let x := PositiveCell.trial z
    Hits C hr JointTicks.run x (target (cls C x)) →
      Hits C hr (writeServe site) x (target (cls C x)) := by
  intro x yes
  exact (bare_goals C hc hr z _).mpr ((six_tick_goals C hc hr z _).mp yes).2

theorem same_original_account (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    bare ∈ Retarget.joints C hr gTwo (carried C hr) ∧
    timed ∈ Retarget.joints C hr gTwo (carried C hr) ∧
    resource gTwo bare.val = resource gTwo timed.val ∧
    calibration gTwo (resource gTwo bare.val) = 3 := by
  exact ⟨(FirstPairRecord.complete_joint C hr site).2,(JointTicks.full_joint C hr).2,
    SignRequirement.bare_records.trans JointTicks.resource_identical.symm,
    (LocalSeedControl.bare_full_service C hc hr).2.2.2.2⟩

/-- At the writing boundary, the scaled raw state actually differs while
every fixed observation of its physical class gives the same answer. -/
theorem after_write_observation {A : Type*} (C : NNReal)
    (read : APFB01.PhysicalState (InClass C gTwo) → A) :
    act (writer site) (JointTicks.arrived true) ≠ occTwo site ∧
    read (cls C (act (writer site) (JointTicks.arrived true))) = read (cls C (occTwo site)) := by
  have result := JointTicks.original_physical_occupant C
  exact ⟨result.2.1,congrArg read result.2.2.1⟩

/-- When the local singlet is removed, the already named physical finish
itself distinguishes the two complete processes on the same incoming-only
reinforcing input. No change is made to the target, task or word tariff. -/
theorem remote_only_named_target (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    let goal := fun y => y = cls C (ServingMotion.finish (occTwo site))
    Hits C hr JointTicks.run (RemotePreparation.start true) goal ∧
    ¬ Hits C hr (writeServe site) (RemotePreparation.start true) goal := by
  dsimp only
  obtain ⟨ran,_,full,_⟩ := RemotePreparation.earliest_service C hr
  have priced := ((JointTicks.sign_selects_service C hc true).mpr rfl).2
  have admitted : InClass C gTwo (RemotePreparation.start true) timed.val :=
    ⟨⟨_,ran⟩,priced⟩
  exact ⟨⟨admitted,_,ran,full,(JointTicks.original_physical_occupant C).2.2.2⟩,
    fun won => RemovalContract.bare_unavailable C true won.1⟩

#print axioms remote_only_named_target

#print axioms bare_goals
#print axioms six_tick_goals
#print axioms positive_target_containment
#print axioms same_original_account
#print axioms after_write_observation
end APFOne.EndpointTarget
