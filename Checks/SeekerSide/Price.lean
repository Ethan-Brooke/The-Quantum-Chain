import B06QuarterResult

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFOne.RemoteRepair

/-- Every original protocol that serves the complete retargeted task with its
actual support contains every one of the original paid records. -/
theorem full_service_contains_original_records (C : NNReal) (hr : Respects C) (p q : V3)
    (u : Pr gTwo)
    (service : u ∈ Retarget.joints C hr gTwo (Retarget.alignment C hr p (field p q)).carried) :
    resource gTwo (pKeepTwo p).val ⊆ resource gTwo u.val := by
  intro r retained
  obtain ⟨S, _, _, servesS, needed⟩ :=
    every_record_kept_in_the_one_world_is_drawn gTwo (pKeepTwo p) r retained
  apply needed u
  intro d hd
  have held := (the_occupants_protocol_draws_exactly_the_three p).2 d trivial (servesS d hd)
  let t := (Retarget.tasks C hr gTwo).symm d
  have ht : t ∈ (alignTwo C hr p).carried :=
    Finset.mem_map.mpr ⟨d, held, rfl⟩
  obtain ⟨s, hs, sufficient, _⟩ := service t ht
  refine ⟨s, hs, ?_, trivial⟩
  simpa only [t, Equiv.apply_symm_apply] using sufficient

/-- For the fixed complete task, the unique minimizing record set is attained
by the actual three-record server, even for the unreachable two-site carrier. -/
theorem full_service_minimum_iff_same_records (C : NNReal) (hr : Respects C) (p q : V3)
    (u : Pr gTwo)
    (service : u ∈ Retarget.joints C hr gTwo (Retarget.alignment C hr p (field p q)).carried) :
    3 ≤ calibration gTwo (resource gTwo u.val) ∧
    (calibration gTwo (resource gTwo u.val) = 3 ↔
      resource gTwo u.val = resource gTwo (pKeepTwo p).val) := by
  have inc := full_service_contains_original_records C hr p q u service
  have base := ServingMotion.exact_bill p
  rw [← base]
  constructor
  · exact Nat.cast_le.mpr (Finset.card_le_card inc)
  · constructor
    · intro same
      apply Eq.symm
      apply Finset.eq_of_subset_of_card_le inc
      exact Nat.cast_le.mp (show ((resource gTwo u.val).card : NNReal) ≤
        ((resource gTwo (pKeepTwo p).val).card : NNReal) from same.le)
    · exact fun eq => congrArg (calibration gTwo) eq

#print axioms full_service_contains_original_records
#print axioms full_service_minimum_iff_same_records
end APFOne.RemoteRepair
