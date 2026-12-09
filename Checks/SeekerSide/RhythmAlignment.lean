import OccupiedRhythm
import B06QuarterResult

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper1.RecordOccupant
open APFB06.ByTheTie APFOne.ByTheTie APFOne.TurnWriter APFOne.OccupiedRhythm

namespace APFOne.OccupiedRestoration

/-- Each complete alignment keeps the literal singlet grid and the exact builder task;
only the modulator preparation is chosen by the slow/fast control. -/
noncomputable def ringAlignment (C : NNReal) (hr : Respects C) (p : V3) (b : Bool) :
    Retarget.Align C hr gTwo where
  carrier := APFB01.physicalClass (InClass C gTwo) (compareStart (occTwo p) b)
  carried := (alignTwo C hr p).carried
  active := by
    intro t h
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp h
    rcases Finset.mem_insert.mp hd with eq | image
    · subst d
      exact decide_eq_true rfl
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp image
      fin_cases i <;> rfl

/-- Each candidate may be the selected singleton in the supplied history-scoped
actual-use B06. The whole allowed member relation is exactly opposition in each
candidate, each original member stays raw, and the complete original serving
process both belongs to the actual-use class and executes at this very carrier. -/
theorem rhythm_control_as_occupied (C : NNReal) (hC : 1 ≤ C) (p : V3) (b : Bool) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC
    let a := ringAlignment C hr p b
    let x := compareStart (occTwo p) b
    Retarget.Proposed C hr {⟨gTwo,a⟩} ∧
    APFB01.physicalClass (InClass C gTwo) x = a.carrier ∧
    a.carried = (alignTwo C hr p).carried ∧
    WhollyJointByTheTie sideOfWay (foundInTurn (x.1.2 p p)) theTie Finset.univ (differ sideOfWay 0 1) ∧
    (∀ r : Two, r ∈ allowed (foundInTurn (x.1.2 p p)) theTie ↔ r 1 = !r 0) ∧
    pKeepTwo p ∈ Retarget.joints C hr gTwo a.carried ∧
    InClass C gTwo x (pKeepTwo p).val ∧
    Executes step (pKeepTwo p).val.2 x (ServingMotion.finish x) ∧
    calibration gTwo (resource gTwo (pKeepTwo p).val) = 3 := by
  dsimp only
  let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC
  have prior := Retarget.field_transfer_from_pass223 C hC p (occTwo p).1.2
  have selected := Retarget.transfer C hr gTwo
    (Retarget.alignment C hr p (occTwo p).1.2) (ringAlignment C hr p b) rfl prior.1
  obtain ⟨joint,run,admitted,price⟩ :=
    Retarget.serves_every_representative C hC hr p (ringAlignment C hr p b) rfl
      (compareStart (occTwo p) b) rfl
  exact ⟨selected,rfl,rfl,what_can_be_found_in_turn_from_the_tie_is_wholly_joint_by_the_tie p,
    found_in_turn_at_the_tie_iff p,joint,admitted,run,price⟩

/-- The comparison preserves the entire original relation between the two member
readings for any number of coupled knocks, including through a full long cycle. -/
theorem complete_member_readings_throughout (p : V3) (b : Bool) (n : Nat) (s t : Bool) :
    outcomes p (orbit n (compareStart (occTwo p) b)) s t ↔ t = !s :=
  (same_outcomes_at_every_phase p _ s t n).trans (named_outcomes p s t)

#print axioms rhythm_control_as_occupied
#print axioms complete_member_readings_throughout
end APFOne.OccupiedRestoration
