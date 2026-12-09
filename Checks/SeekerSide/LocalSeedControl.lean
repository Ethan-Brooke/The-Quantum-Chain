import SignRequirement

set_option autoImplicit false
set_option maxRecDepth 20000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)

namespace APFOne.LocalSeedControl

/-- Only the local singlet remains. The original grid book is empty.
The spectator marks have exactly their original preparation. -/
noncomputable abbrev start : St gTwo :=
  ((fun _ => false,onlyAtJ site site TwoWays.singlet),(occTwo site).2)

theorem bare_full_service (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    step gTwo gTwo (writer site) start (occTwo site) ∧
    Executes step (writeServe site) start (ServingMotion.finish (occTwo site)) ∧
    InClass C gTwo start SignRequirement.bare.val ∧
    (∀ t ∈ (alignTwo C hr site).carried, t.val (APFB01.physicalClass (InClass C gTwo)
      (ServingMotion.finish (occTwo site))) = true) ∧
    calibration gTwo (resource gTwo SignRequirement.bare.val) = 3 := by
  have form : step gTwo gTwo (writer site) start (occTwo site) := by
    refine ⟨?_,?_⟩
    · change gainPair false TwoWays.singlet ≠ zeroJ
      decide
    · symm
      apply Prod.ext
      · apply Prod.ext
        · change Function.update (fun _ => false) (pairKey site) true = fun r => decide (r = pairKey site)
          funext r
          by_cases key : r = pairKey site
          · subst r
            simp
          · simp [key]
        · rfl
      · rfl
  have keep := (ServingMotion.named_occupant_sides site).1
  have pair := ((ServingMotion.executes_iff site (occTwo site) _).mp keep).1
  exact ⟨form,⟨_,form,keep⟩,(write_serve_iff C hc 0 site start).mpr form.1,
    FamilyRepair.established C hr site _ pair,SignRequirement.bare_records ▸ ServingMotion.exact_bill site⟩

theorem no_local_return : JointTicks.lap (onlyAtJ site site TwoWays.singlet) site site = zeroJ := by rfl

/-- The same balanced word has no endpoint at any price when both remote packets
are absent. Its actual initial and final registers and literal suffix are unchanged. -/
theorem balanced_unavailable (C : NNReal) :
    (¬ ∃ y, Executes step JointTicks.run start y) ∧
    ¬ InClass C gTwo start JointTicks.asProtocol.val := by
  have none : ¬ ∃ y, Executes step JointTicks.run start y := by
    rintro ⟨_,_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨guard,_⟩,_⟩
    change gainPair false (JointTicks.lap (onlyAtJ site site TwoWays.singlet) site site) ≠ zeroJ at guard
    rw [no_local_return] at guard
    exact guard rfl
  exact ⟨none,fun admitted => none admitted.1⟩

#print axioms bare_full_service
#print axioms no_local_return
#print axioms balanced_unavailable

end APFOne.LocalSeedControl
