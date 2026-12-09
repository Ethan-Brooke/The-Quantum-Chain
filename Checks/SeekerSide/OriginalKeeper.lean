import FormedResponse
import KeeperInterior

set_option autoImplicit false
set_option maxRecDepth 10000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 LawsOfForm APFMark.Inside
open APFOne.TurnWriter APFOne.OccupiedFlight APFOne.ServiceMemory APFOne.RelativeRead
open APFOne.GateSymmetry APFOne.PaidRelativeTurn APFOne.QuarterCriterion
open APFPaper5.K1.SideAndRing (held)
namespace APFOne.OriginalKeeper

/-- An already executable original server runs on any other marks with the
same entering grid, and produces the very same output grid. -/
theorem same_grid_run (q : Pr gTwo) {x u : St gTwo} {z : St q.val.1}
    (same : u.1 = x.1) (run : Executes step q.val.2 x z) :
    ∃ v : St q.val.1, Executes step q.val.2 u v ∧ v.1 = z.1 := by
  rcases q with ⟨w,gp,_,mp,⟨row,rfl⟩,rfl⟩
  obtain ⟨m,first,last⟩ := (executes_append step _ _ _ _).mp run
  obtain ⟨gridRun,_⟩ := (a_grid_word_runs_in_the_one_world_exactly_as_alone _ _ _ _ _).mp first
  obtain ⟨_,⟨_,rfl⟩,rfl⟩ := last
  let mid : St (gp.1,twoModulators) := (m.1,u.2)
  have alt : Executes step (liftGrid twoModulators gp.2) u mid :=
    (a_grid_word_runs_in_the_one_world_exactly_as_alone _ _ _ _ _).mpr ⟨same.symm ▸ gridRun,rfl⟩
  refine ⟨act (.marks gp.1 (.wire twoModulators (prWire twoModulators.dims row))) mid,
    (executes_append step _ _ _ _).mpr ⟨mid,alt,?_⟩,rfl⟩
  exact ⟨_,⟨trivial,rfl⟩,rfl⟩

/-- Keep an arbitrary original selected full protocol, its output context, grid
and *all* declared output readings. The preparatory word can precede it at
exactly its own record bill whenever its charge is already covered. -/
theorem preserve_original_server (C : NNReal) (hr : Respects C) (p : V3) (q : Pr gTwo)
    (joint : q ∈ Retarget.joints C hr gTwo (alignTwo C hr p).carried)
    {x u : St gTwo} {z : St q.val.1} (run : Executes step q.val.2 x z)
    (admit : InClass C gTwo x q.val) (w : Word Fr gTwo gTwo)
    (prep : Executes step w x u) (grid : u.1 = x.1) (covered : charge w ⊆ resource gTwo q.val) :
    ∃ v : St q.val.1, Executes step q.val.2 u v ∧
      Executes step (w.append q.val.2) x v ∧ InClass C gTwo x ⟨q.val.1,w.append q.val.2⟩ ∧
      resource gTwo ⟨q.val.1,w.append q.val.2⟩ = resource gTwo q.val ∧
      v.1 = z.1 ∧ (∀ d : Dist q.val.1, d.val v = d.val z) ∧
      ∃ e : q.val.1.2 = twoModulators,
        readsCell (secondOf (cast (congrArg APFMark.Words.St e) v.2)) = GateWord.ring u := by
  obtain ⟨v,exec,field⟩ := same_grid_run q grid run
  have whole := (executes_append step w q.val.2 x v).mpr ⟨u,prep,exec⟩
  have bill : resource gTwo ⟨q.val.1,w.append q.val.2⟩ = resource gTwo q.val :=
    (charge_append w q.val.2).trans (Finset.union_eq_right.mpr covered)
  have server := KeeperInterior.full_server_ring_at_every_cut C hr p q joint
  refine ⟨v,exec,whole,⟨⟨_,whole⟩,bill ▸ admit.2⟩,bill,field,?_,?_⟩
  · rintro ⟨_,⟨d,rfl⟩|⟨i,rfl⟩⟩
    · exact congrArg (fun g => APFPaper6.TiedGrid.readSide q.val.1.1 d g) field
    · exact (server.2 _ _ exec i).trans (server.2 _ _ run i).symm
  · exact server.1 q.val.2 (.nil _) (Word.append_nil _).symm _ _ exec

/-- The original keeper on its own leaves the damaged internal ring intact.
Its served physical period is four exactly when the incoming damaged ring
already has a four-step future under ordinary knocks. -/
theorem keeper_period_after_damage (C : NNReal) (hc : 1 ≤ C) (p : V3)
    (w : Word Fr gTwo gTwo) {x y : St gTwo} (paid : x.1.1 (pairKey p) = true)
    (damage : Executes step w x y) :
    let out := ServingMotion.finish y
    servedPhase C out 4 ≠ servedPhase C out 2 ↔ held (two (GateWord.ring y)) := by
  have present := BookPersistence.existing_pair_survives w x y (0,0) p false damage paid
  have same : GateWord.ring (ServingMotion.finish y) = GateWord.ring y := by
    let read : (Inside → Form) → GateOrder.RingState := fun cells =>
      (value (cells 9),fun i => value (cells ⟨i.succ.val+9,Nat.add_lt_add_right i.succ.isLt 9⟩))
    change read ((ServingMotion.finish y).2.2) = read (y.2.2)
    exact congrArg read (funext (inside_through_service y))
  have h := (physical_four_iff_survives C hc p (ServingMotion.finish y) present).trans
    (held_iff_asymmetry_survives _).symm
  change _ ↔ held (two (GateWord.ring (ServingMotion.finish y))) at h
  rwa [same] at h

#print axioms same_grid_run
#print axioms preserve_original_server
#print axioms keeper_period_after_damage
end APFOne.OriginalKeeper
