import RemoteArrival

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside (twoModulators)
open APFOne.TurnWriter APFOne.OccupiedFlight APFOne.SignSchedule
open APFOne.TicksBeforePair (site low high twiceSinglet)

namespace APFOne.RemotePreparation

private theorem unique {g h : Ctx} (w : Word Fr g h) {x : St g} {y z : St h}
    (left : Executes step w x y) (right : Executes step w x z) : y = z := by
  induction w with
  | nil => exact left.symm.trans right
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,left⟩ := left
    obtain ⟨_,⟨_,rfl⟩,right⟩ := right
    exact ih left right

theorem prefix_arrival {w : Word TiedGrid.Fr (0,0) (0,0)} {n m : Nat} (h : GridTicks w n m)
    (b : Bool) : Executes step (liftGrid twoModulators w) (start b) (atRead n m b) :=
  (a_grid_word_runs_in_the_one_world_exactly_as_alone twoModulators w _ _ _).mpr ⟨grid_execution h _ _,rfl⟩

theorem admitted_upto_six {w : Word TiedGrid.Fr (0,0) (0,0)} {n m : Nat} (h : GridTicks w n m)
    (bound : n + m ≤ 6) (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
    InClass C gTwo (start b) ⟨gTwo,run w⟩ ↔ n = 3 ∧ m = 3 ∧ b = true := by
  rw [← guard_upto_six h bound b]
  have reached := prefix_arrival h b
  constructor
  · rintro ⟨⟨y,done⟩,_⟩
    obtain ⟨z,before,_,⟨guard,_⟩,_⟩ := (executes_append step (liftGrid twoModulators w) (writeServe site) (start b) y).mp done
    have same := unique (liftGrid twoModulators w) before reached
    exact same ▸ guard
  · intro guard
    obtain ⟨⟨y,tail⟩,_⟩ := (write_serve_iff C hc 0 site _).mpr guard
    exact ⟨⟨y,(executes_append step (liftGrid twoModulators w) (writeServe site) (start b) y).mpr ⟨_,reached,tail⟩⟩,
      bill h ▸ (ServingMotion.admitted_from_start C hc site Finset.univ).2⟩

private theorem same_write (f g : JField) (value : f site site = g site site) :
    act (writer site) (((fun _ => false,f),(occTwo site).2) : St gTwo) =
    act (writer site) (((fun _ => false,g),(occTwo site).2) : St gTwo) := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · exact congrArg (fun v => onlyAtJ site site (gainPair false v)) value
  · rfl

/-- The earliest successful word reaches the very same *raw* state after the
writer as the previous six-tick experiment, then serves every carried task. -/
theorem earliest_service (C : NNReal) (hr : Respects C) :
    let x := act (writer site) (JointTicks.arrived true)
    let y := ServingMotion.finish x
    Executes step JointTicks.run (start true) y ∧
    Executes step (pKeepTwo site).val.2 x y ∧
    (∀ t ∈ (alignTwo C hr site).carried, t.val (APFB01.physicalClass (InClass C gTwo) y) = true) ∧
    calibration gTwo (resource gTwo JointTicks.asProtocol.val) = 3 := by
  have h : GridTicks JointTicks.gridTicks 3 3 :=
    .first (.first (.first (.second (.second (.second (.nil _))))))
  have guard := (guard_upto_six h (by decide) true).mpr ⟨rfl,rfl,rfl⟩
  have value : secondN 3 0 (firstN 3 0 (field true)) site site = twiceSinglet := by rfl
  have oldValue := JointTicks.two_paths_one_output.2.2.2.2.1
  have same := same_write (secondN 3 0 (firstN 3 0 (field true)))
    (JointTicks.lap (JointTicks.field true true true)) (value.trans oldValue.symm)
  have form : step gTwo gTwo (writer site) (atRead 3 3 true) (act (writer site) (JointTicks.arrived true)) :=
    ⟨guard,same.symm⟩
  obtain ⟨_,keep,_,full,paid⟩ := JointTicks.serves_all_on_selected_branch C hr
  exact ⟨(executes_append step JointTicks.ticks (writeServe site) (start true) _).mpr
    ⟨_,prefix_arrival h true,_,form,keep⟩,
    keep,full,paid⟩

/-- Requiring one successful full read with the local singlet absent already
forces the original, seeded comparison to distinguish signs. The success
hypothesis leaves the sign and the allocation of ticks unspecified. -/
theorem service_transfers_to_seeded_selection {w : Word TiedGrid.Fr (0,0) (0,0)} {n m : Nat}
    (h : GridTicks w n m) (bound : n + m ≤ 6) (C : NNReal) (hc : 1 ≤ C)
    (service : ∃ b, InClass C gTwo (start b) ⟨gTwo,run w⟩) :
    n = 3 ∧ m = 3 ∧ ∀ b,
      InClass C gTwo (JointTicks.start b) ⟨gTwo,run w⟩ ↔ b = true := by
  obtain ⟨b,served⟩ := service
  obtain ⟨rfl,rfl,_⟩ := (admitted_upto_six h bound C hc b).mp served
  exact ⟨rfl,rfl,fun sign => selects h (by decide) (by decide) (by decide) C hc sign⟩

#print axioms service_transfers_to_seeded_selection
#print axioms original_off_site
#print axioms guard_upto_six
#print axioms admitted_upto_six
#print axioms earliest_service

end APFOne.RemotePreparation
