import ProtocolPhase

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm

namespace APFOne.RelativeRecombination

def secondKnock : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators knockSecondWire)

def shifted (x : St gTwo) : St gTwo := (x.1,knockSecond x.2)

theorem original_second_knock_executes (x : St gTwo) :
    Executes step (Word.single secondKnock) x (shifted x) := by
  exact ⟨shifted x,⟨trivial,Prod.ext rfl
    (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two x.2).2.symm⟩,rfl⟩

def represented (x : St gTwo) := twoAsHeld (firstOf x.2) (secondOf x.2)

/-- The supplied K3 representation separates a genuine relative knock even
where every original protocol and all its declared output readings are blind. -/
theorem relative_cross_and_original_protocols (C : NNReal) (x : St gTwo)
    (own : ∀ i, value (x.2.1 i) = true)
    (settled : APFPaper5.K1.SideAndRing.held (readsCell (secondOf x.2))) :
    Executes step (Word.single secondKnock) x (shifted x) ∧
    (APFPaper5.K3.crossRe (represented (shifted x)) ≠ APFPaper5.K3.crossRe (represented x) ∨
     APFPaper5.K3.crossIm (represented (shifted x)) ≠ APFPaper5.K3.crossIm (represented x)) ∧
    ∀ p : Pr gTwo, (InClass C gTwo x p.val ↔ InClass C gTwo (shifted x) p.val) ∧
      ∀ (v z : St p.val.1), Executes step p.val.2 x v → Executes step p.val.2 (shifted x) z →
        ∀ d : Dist p.val.1, d.val v = d.val z := by
  refine ⟨original_second_knock_executes x,
    APFMark.Wired.in_one_context_one_two_or_three_knocks_of_one_place_alone_change_a_cross_term
       x.2 settled 1 (by decide) (by decide),?_⟩
  apply OriginalProtocolPhase.same_grid_and_listed_sides C x (shifted x) rfl
  intro i
  have still : (shifted x).2.1 i = x.2.1 i := by fin_cases i <;> rfl
  change (value (x.2.1 i) || _) = (value ((shifted x).2.1 i) || _)
  rw [still,own]
  rfl

/-- An explicit serving preparation with both own cells marked and the second
eight-gate ring settled at its original blank input. The grid is arbitrary. -/
def ready (x : St gTwo) : St gTwo :=
  (x.1,(fun _ => marked,fun j => if j.val == 10 || j.val == 13 || j.val == 16 then marked else Form.blank))

theorem ready_supply (x : St gTwo) :
    (∀ i, value ((ready x).2.1 i) = true) ∧
    APFPaper5.K1.SideAndRing.held (readsCell (secondOf (ready x).2)) := by
  refine ⟨fun _ => rfl,funext ?_⟩
  intro i
  fin_cases i <;> rfl


/-- The explicit settled preparation and its relative-knock successor each
run the same original full-task service with its exact bill. -/
theorem ready_serves_original (C : NNReal) (hC : 1 ≤ C) (p : V3) :
    let x := ready (occTwo p)
    ∀ s ∈ [x,shifted x],
      InClass C gTwo s (pKeepTwo p).val ∧
      Executes step (pKeepTwo p).val.2 s (ServingMotion.finish s) ∧
      calibration gTwo (resource gTwo (pKeepTwo p).val) = 3 := by
  dsimp only
  intro s mem
  have paid : s.1.1 (TurnWriter.pairKey p) = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> exact decide_eq_true rfl
  obtain ⟨admit,run,_,bill⟩ := KnockProfile.every_phase_serves_original C hC p s paid 0
  exact ⟨admit,run,bill⟩

#print axioms ready_serves_original

#print axioms relative_cross_and_original_protocols
#print axioms ready_supply
end APFOne.RelativeRecombination
