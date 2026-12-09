import PaidFormationSelection

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFB07Target
open APFPaper6.TiedGrid (recOfDn a_record_tells_what_it_is_of a_reading_is_of_its_record)

namespace APFOne.FormationSelection

/-- B02 side freedom holds even with the entire hidden grid field fixed in advance,
in every original context. Occupancy is not imposed on these potential states. -/
theorem every_pattern_at_fixed_field (g : Ctx) (field : APFPaper6.TwoWaysGrid.JField)
    (v : Dist g → Bool) :
    ∃ x : St g, x.1.2 = field ∧ ∀ d : Dist g, d.val x = v d := by
  classical
  let gd := fun k => (⟨gridSide g k,Or.inl ⟨k,rfl⟩⟩ : Dist g)
  let md := fun i => (⟨marksSide g i,Or.inr ⟨i,rfl⟩⟩ : Dist g)
  let book := fun r => decide (∃ k, recOfDn g.1 k = r ∧ v (gd k) = true)
  obtain ⟨marks,hm⟩ := g.2.free (fun i => v (md i))
  refine ⟨((book,field),marks),rfl,?_⟩
  rintro ⟨d,⟨k,rfl⟩ | ⟨i,rfl⟩⟩
  · change APFPaper6.TiedGrid.readSide g.1 k (book,field) = v (gd k)
    rw [a_reading_is_of_its_record]
    apply Bool.eq_iff_iff.mpr
    change decide _ = true ↔ _
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨j,hj,hv⟩
      exact (a_record_tells_what_it_is_of g.1 hj) ▸ hv
    · exact fun hv => ⟨k,rfl,hv⟩
  · exact hm i

abbrev taskView (p : V3) (x : St gTwo) (d : {d : Dist gTwo // d ∈ heldTwo p}) := d.val.val x

noncomputable abbrev taskInterface (C : NNReal) (p : V3) :=
  recorded (taskView p) (fun _ => 1) 1 (cap C gTwo)

/-- A family of original readings determines another family's readings only if
it includes every one of them. A single flipped bit witnesses a missing coordinate. -/
private theorem subset_of_determination (F G : Finset (Dist gTwo)) (p : V3)
    (h : ∀ x y : St gTwo, (∀ d ∈ F, d.val x = d.val y) → ∀ d ∈ G, d.val x = d.val y) :
    G ⊆ F := by
  classical
  intro d member
  by_contra absent
  obtain ⟨x,_,hx⟩ := every_pattern_at_fixed_field gTwo (occTwo p).1.2 (fun _ => false)
  obtain ⟨y,_,hy⟩ := every_pattern_at_fixed_field gTwo (occTwo p).1.2 (fun e => decide (e = d))
  have agree : ∀ e ∈ F, e.val x = e.val y := by
    intro e he
    have ne : e ≠ d := fun eq => absent (eq ▸ he)
    simp [hx,hy,ne]
  have different := h x y agree d member
  simp [hx,hy] at different

theorem only_full_family_settles_task (C : NNReal) (hC : 1 ≤ C) (p : V3)
    (F : Finset (Dist gTwo)) :
    Admissible (taskInterface C p) F ↔ F = heldTwo p := by
  constructor
  · rintro ⟨exactly,_⟩
    apply Finset.Subset.antisymm
    · apply subset_of_determination (heldTwo p) F p
      intro x y same
      apply (exactly x y).mpr
      exact funext (fun d => same d.val d.property)
    · apply subset_of_determination F (heldTwo p) p
      intro x y same d hd
      exact congrFun ((exactly x y).mp same) ⟨d,hd⟩
  · rintro rfl
    exact actual_family_settles_its_task C hC p

/-- The actual complete recorded task has a unique cheapest family and satisfies
R4 at this interface. Its target is the same for the two carrier choices. -/
theorem actual_minimum_and_R4 (C : NNReal) (hC : 1 ≤ C) (p : V3) :
    let I := taskInterface C p
    IsCheapestAmong I (Admissible I) (heldTwo p) ∧ ControlledSelection I (Admissible I) := by
  classical
  let I := taskInterface C p
  have one : ∀ F, Admissible I F ↔ F = heldTwo p := only_full_family_settles_task C hC p
  have best : IsCheapestAmong I (Admissible I) (heldTwo p) :=
    ⟨(one _).mpr rfl,fun G hG => (one G).mp hG ▸ le_rfl⟩
  refine ⟨best,fun _ => ⟨{heldTwo p},Finset.singleton_nonempty _,?_,?_⟩⟩
  · intro F
    rw [Finset.mem_singleton]
    exact ⟨fun e => e ▸ best,fun h => (one F).mp h.1⟩
  · intro F hF G hG
    have eq := (Finset.mem_singleton.mp hF).trans (Finset.mem_singleton.mp hG).symm
    refine ⟨Equiv.refl _,⟨fun _ => rfl,Equiv.refl _,fun _ _ => rfl,fun _ _ => Iff.rfl⟩,?_⟩
    simpa using eq

#print axioms every_pattern_at_fixed_field
#print axioms only_full_family_settles_task
#print axioms actual_minimum_and_R4
end APFOne.FormationSelection
