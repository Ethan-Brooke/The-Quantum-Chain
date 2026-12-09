import OtherTaskProbe

set_option autoImplicit false
open APFPaper1.Continuation APFMark.Inside LawsOfForm
open APFOne.TurnWriter APFOne.RelativeRecombination APFPaper5.K3
open APFOne.TicksBeforePair (site)

namespace APFOne.Sib263Comparison

-- The original two blank-record controls used by OtherTaskProbe.
private def signMarks (turned : Bool) : APFMark.Words.St twoModulators :=
  (fun _ => LawsOfForm.Form.blank, fun j =>
    if j.val = 0 ∨ j.val = 9 ∨ (turned = true ∧ j.val = 13)
    then LawsOfForm.marked else LawsOfForm.Form.blank)

private def signStart (turned : Bool) : St gTwo :=
  FirstPairRecord.start site false (signMarks turned)

/-- Algebraic response to the equal-sum projector if the two held components
are embedded coherently. The two controls each have squared norm four.
The factor eight accounts for that norm and the projector's factor of two. -/
noncomputable def equalSumWeight (h : Held2) : ℝ :=
  ((h.a1 + h.b1)^2 + (h.a2 + h.b2)^2) / 8

theorem held_values :
    represented (signStart false) = (⟨1,1,1,1⟩ : Held2) ∧
    represented (signStart true) = (⟨1,1,-1,1⟩ : Held2) := ⟨rfl, rfl⟩

theorem relative_cross_terms :
    let a := represented (signStart false)
    let b := represented (signStart true)
    (crossRe a, crossIm a) = (2,0) ∧ (crossRe b, crossIm b) = (0,-2) := by
  dsimp only
  rw [held_values.1, held_values.2]
  norm_num [crossRe, crossIm]

theorem equal_sum_on_the_two_controls :
    equalSumWeight (represented (signStart false)) = 1 ∧
    equalSumWeight (represented (signStart true)) = 1/2 := by
  rw [held_values.1, held_values.2]
  norm_num [equalSumWeight]

end APFOne.Sib263Comparison

#print axioms APFOne.Sib263Comparison.held_values
#print axioms APFOne.Sib263Comparison.relative_cross_terms
#print axioms APFOne.Sib263Comparison.equal_sum_on_the_two_controls
