import RingMark
set_option autoImplicit false
namespace Seeker.RingTest
open APFOne.FamilyOnTheRing APFSib.UnitWays APFPaper5.K1.SideAndRing

-- The selector may inspect the entire settled ring. Its output is a rest/knock bit.
theorem noPrivateSelector (choose : St → Bool)
    (inv : ∀ z, held z → choose (knock z) = choose z) (x : D) :
    choose (state x) = choose (state a) := by
  have step (y : D) : choose (state (J y)) = choose (state y) := by
    rw [← (stateFacts y).2.2]
    exact inv _ (stateFacts y).1
  obtain ⟨i,j⟩ := x
  cases i <;> cases j
  · rfl
  · exact (step (J (J a))).trans ((step (J a)).trans (step a))
  · exact step a
  · exact (step (J a)).trans (step a)

-- One and the same reference family for the intermediate predicate and final test.
theorem signedRead :
    against F = 0 ∧ against G = 0 ∧
    against (tested F) = -4 ∧ against (tested G) = 0 := by
  have eq (c d : Ctx2) : against [c,d] = against [c] + against [d] := by
    simp [against,countOne]
  refine ⟨localValues.2.2.1,localValues.2.2.2,?_,?_⟩
  · rw [referenceSplit.1,eq,againstEach,againstEach]; decide
  · rw [referenceSplit.2.1]; exact localValues.2.2.2

theorem bitCannotDescend :
    ¬ ∃ k : APFPaper6.TurnRule3.Num4 → Bool, ∀ L, ready L →
      decide (against (tested L) ≠ 0) = k (N L) := by
  rintro ⟨k,h⟩
  have f := h F inputsReady.1
  have g := h G inputsReady.2
  rw [signedRead.2.2.1,outcomes.1] at f
  rw [signedRead.2.2.2,outcomes.2.1] at g
  exact Bool.noConfusion (f.trans g.symm)

end Seeker.RingTest
