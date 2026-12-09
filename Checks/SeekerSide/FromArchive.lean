import Retarget
import Theorems.Thm_APFOne_with_actual_use_using_a_record_can_fail_and_the_one_world_still_meets_every_declared_form_and_the_proposed_reduced_B06_at_both_occupants

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.ServingMotion

namespace APFOne.Retarget

theorem field_transfer_from_pass223 (C : NNReal) (hC : 1 ≤ C) (p0 : V3) (F : JField) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC
    Proposed C hr {⟨gTwo,alignment C hr p0 F⟩} ∧
    pKeepTwo p0 ∈ joints C hr gTwo (alignment C hr p0 F).carried ∧
    InClass C gTwo (stateAt p0 F) (pKeepTwo p0).val ∧
    Executes step (pKeepTwo p0).val.2 (stateAt p0 F) (finish (stateAt p0 F)) ∧
    calibration gTwo (resource gTwo (pKeepTwo p0).val) = 3 := by
  exact field_transfer C hC _ p0 F
    (the_one_world_meets_the_proposed_form_with_actual_use_and_its_occupant_where_the_coupled_step_lives C hC p0)

#print axioms field_transfer_from_pass223
end APFOne.Retarget

