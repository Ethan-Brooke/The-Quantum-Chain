import FirstPairRecord
import ScaleProfile

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside (twoModulators)
open APFOne.TurnWriter APFOne.OccupiedFlight
namespace APFOne.TicksBeforePair

def site : V3 := ⟨0,0,0⟩
def low : V3 := ⟨-1,-1,-1⟩
def high : V3 := ⟨1,1,1⟩

/-- In each remote product the first way has two equal-magnitude components
and the second stays at the meeting on one definite heading. The local
term is identical for either phase. -/
def packets (on : Bool) : JField := fun p q =>
  if q = site then
    if p = site then TwoWays.singlet
    else if p = low then TwoWays.pairOf ⟨1,0,0,if on then -1 else 1⟩ ⟨0,0,1,0⟩
    else if p = high then TwoWays.pairOf ⟨1,0,0,if on then 1 else -1⟩ ⟨1,0,0,0⟩
    else zeroJ
  else zeroJ

def lap (F : JField) : JField := tickFirst 0 (tickFirst 2 (tickFirst 1 F))
def twiceSinglet : TwoWays.Joint2 := (⟨0,0,2,0⟩,⟨-2,0,0,0⟩)

theorem actual_meeting_values :
    (∀ b, packets b site site = TwoWays.singlet) ∧
    lap (packets true) site site = twiceSinglet ∧ lap (packets false) site site = zeroJ := by
  exact ⟨fun _ => rfl,rfl,rfl⟩

noncomputable def start (b : Bool) : St gTwo := ((fun _ => false,packets b),(occTwo site).2)
noncomputable def arrived (b : Bool) : St gTwo := ((fun _ => false,lap (packets b)),(occTwo site).2)

def gridTicks : Word TiedGrid.Fr (0,0) (0,0) :=
  .cons (.tick1 (0,0)) (.cons (.tick1 (1,0)) (.cons (.tick1 (2,0)) (.nil _)))

def ticks : Word Fr gTwo gTwo := liftGrid twoModulators gridTicks

theorem arrival (b : Bool) : Executes step ticks (start b) (arrived b) :=
  ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem free : charge ticks = ∅ := by
  simp [ticks,gridTicks,liftGrid,charge,keptByFragments,keptFrag,TiedGrid.kf]

def run : Word Fr gTwo gTwo := ticks.append (writeServe site)

def asProtocol : Pr gTwo :=
  ⟨⟨gTwo,run⟩, by
    let gw : Word TiedGrid.Fr (0,0) (0,0) :=
      gridTicks.append (.cons (.mkPair (0,0) site false) (TiedGrid.pKeep site).val.2)
    refine ⟨⟨(0,0),gw⟩,?_,(APFMark.Words.pOf twoModulators
      (APFMark.Inside.marksAt twoModulators Finset.univ)).val,Subtype.property _,rfl⟩
    intro r hr
    change r ∈ (∅ : Finset _) ∪ (∅ ∪ (∅ ∪ ({pairKey site} ∪ ({pairKey site} ∪ ∅)))) at hr
    have key : r = pairKey site := by simpa using hr
    exact ⟨Sum.inr (site,false),key⟩⟩

theorem resource_identical : resource gTwo asProtocol.val = resource gTwo (pKeepTwo site).val := by
  change charge (ticks.append (writeServe site)) = _
  rw [charge_append,free,Finset.empty_union]
  exact bill_at_every_phase 0 site

theorem full_joint (C : NNReal) (hr : Respects C) :
    (∀ D : Dist gTwo, supportOf gTwo asProtocol D = supportOf gTwo (pKeepTwo site) D) ∧
    asProtocol ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried := by
  have maintained : maint gTwo asProtocol = maint gTwo (pKeepTwo site) :=
    congrArg (fun rs : Finset (Rec gTwo) => (rs : Set (Rec gTwo))) resource_identical
  have same (D : Dist gTwo) : supportOf gTwo asProtocol D = supportOf gTwo (pKeepTwo site) D := by
    simp only [supportOf,maintained]
  refine ⟨same,?_⟩
  intro t ht
  obtain ⟨s,sub,read,uses⟩ := InstalledUse.full_joint_with_actual_use C hr site t ht
  exact ⟨s,maintained.symm ▸ sub,read,uses.trans (same _).symm⟩

private theorem bare_form (b : Bool) : step gTwo gTwo (writer site) (start b) (occTwo site) := by
  refine ⟨?_,?_⟩
  · change gainPair false (packets b site site) ≠ zeroJ
    rw [actual_meeting_values.1]
    decide
  · symm
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · change Function.update (fun _ => false) (pairKey site) true = fun r => decide (r = pairKey site)
      funext r
      by_cases h : r = pairKey site
      · subst r; simp
      · simp [h]
    · rfl

theorem bare_serves_both (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
    step gTwo gTwo (writer site) (start b) (occTwo site) ∧
    Executes step (writeServe site) (start b) (ServingMotion.finish (occTwo site)) ∧
    InClass C gTwo (start b) ⟨gTwo,writeServe site⟩ := by
  have form := bare_form b
  exact ⟨form,⟨_,form,(ServingMotion.named_occupant_sides site).1⟩,(write_serve_iff C hc 0 site _).mpr form.1⟩

theorem sign_selects_service (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
    InClass C gTwo (start b) asProtocol.val ↔ b = true := by
  have guard : runs (writer site) (arrived b) ↔ b = true := by
    change (gainPair false (lap (packets b) site site) ≠ zeroJ) ↔ b = true
    cases b
    · rw [actual_meeting_values.2.2]; decide
    · rw [actual_meeting_values.2.1]; decide
  constructor
  · rintro ⟨⟨y,h⟩,_⟩
    obtain ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨g,_⟩,_⟩ := h
    exact guard.mp g
  · intro h
    have tail := (write_serve_iff C hc 0 site _).mpr (guard.mpr h)
    obtain ⟨⟨y,t⟩,_⟩ := tail
    exact ⟨⟨y,(executes_append step ticks (writeServe site) _ _).mpr ⟨_,arrival b,t⟩⟩,
      resource_identical ▸ (ServingMotion.admitted_from_start C hc site Finset.univ).2⟩

theorem serves_all_on_selected_branch (C : NNReal) (hr : Respects C) :
    let x := act (writer site) (arrived true)
    let y := ServingMotion.finish x
    Executes step run (start true) y ∧ Executes step (pKeepTwo site).val.2 x y ∧
    x.1.2 = onlyAtJ site site twiceSinglet ∧
    (∀ t ∈ (alignTwo C hr site).carried, t.val (APFB01.physicalClass (InClass C gTwo) y) = true) ∧
    calibration gTwo (resource gTwo asProtocol.val) = 3 := by
  let x := act (writer site) (arrived true)
  have paid : x.1.1 (pairKey site) = true := by
    change Function.update (fun _ => false) (pairKey site) true (pairKey site) = true
    exact Function.update_self ..
  have service := (ServingMotion.executes_iff site x _).mpr ⟨paid,rfl⟩
  have guard : runs (writer site) (arrived true) := by
    change gainPair false (lap (packets true) site site) ≠ zeroJ
    rw [actual_meeting_values.2.1]; decide
  refine ⟨(executes_append step ticks (writeServe site) _ _).mpr
    ⟨_,arrival true,_,⟨guard,rfl⟩,service⟩,service,?_,FamilyRepair.established C hr site x paid,?_⟩
  · change onlyAtJ site site (gainPair false (lap (packets true) site site)) = _
    rw [actual_meeting_values.2.1]; rfl
  · rw [resource_identical,ServingMotion.exact_bill]

/-- The selected branch reaches exactly the B01 class of the named occupant.
Its raw carrier has twice the grid amplitude. The equality of continuations
at nonzero scale is the previously installed ScaleProfile theorem. -/
theorem original_physical_occupant (C : NNReal) :
    let x := act (writer site) (arrived true)
    x = ScaleProfile.state 2 (occTwo site) ∧ x ≠ occTwo site ∧
    APFB01.physicalClass (InClass C gTwo) x = APFB01.physicalClass (InClass C gTwo) (occTwo site) ∧
    APFB01.physicalClass (InClass C gTwo) (ServingMotion.finish x) =
      APFB01.physicalClass (InClass C gTwo) (ServingMotion.finish (occTwo site)) := by
  have scaled : act (writer site) (arrived true) = ScaleProfile.state 2 (occTwo site) := by
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · have book := congrArg (fun y : St gTwo => y.1.1) (bare_form true).2.symm
      exact book
    · change onlyAtJ site site (gainPair false (lap (packets true) site site)) =
        ScaleProfile.field 2 (onlyAtJ site site TwoWays.singlet)
      rw [actual_meeting_values.2.1,← ScaleProfile.localized]
      rfl
  have different : ScaleProfile.state 2 (occTwo site) ≠ occTwo site := by
    intro eq
    have bad := congrArg (fun z : St gTwo => (z.1.2 site site).1.y) eq
    exact (by decide : (2 : ℤ) ≠ 1) bad
  refine ⟨scaled,scaled ▸ different,scaled ▸ ScaleProfile.physical C 2 (by decide) _,?_⟩
  rw [scaled]
  exact ScaleProfile.physical C 2 (by decide) (ServingMotion.finish (occTwo site))

#print axioms original_physical_occupant

#print axioms actual_meeting_values
#print axioms free
#print axioms full_joint
#print axioms bare_serves_both
#print axioms sign_selects_service
#print axioms serves_all_on_selected_branch
end APFOne.TicksBeforePair
