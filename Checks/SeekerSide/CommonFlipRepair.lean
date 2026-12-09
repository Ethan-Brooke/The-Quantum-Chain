import TwoWaysRepair

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid

namespace APFOne.TurnWriter

/-- These are the original successive readings of the two ways at the meeting. -/
def outcomes (p : V3) (x : St gTwo) (s t : Bool) : Prop :=
  APFPaper6.TiedGrid.canBe (x.1.2 p p) (s,t)

/-- Simultaneous reversal has two orbits on two Boolean readings. A proper
allowed set that contains an opposed outcome and respects the reversal is one orbit. -/
theorem sharp_of_common_flip (A : Bool → Bool → Prop)
    (flip : ∀ s t, A s t → A (!s) (!t)) (opp : ∃ s, A s (!s))
    (proper : ∃ s t, ¬ A s t) : ¬ ∃ s, A s s := by
  rintro ⟨s,hs⟩
  obtain ⟨t,ht⟩ := opp
  obtain ⟨i,j,no⟩ := proper
  have hs' := flip s s hs
  have ht' := flip t (!t) ht
  cases s <;> cases t <;> cases i <;> cases j <;> simp_all

/-- Applying the full order-four action to those same two side labels is
transitive on the four outcomes. An invariant inhabited set then contains them all. -/
theorem full_turn_forces_all (A : Bool → Bool → Prop)
    (turn : ∀ s t, A s t → A (!t) s) (inhabited : ∃ s t, A s t) :
    ∀ i j, A i j := by
  obtain ⟨s,t,h⟩ := inhabited
  have h1 := turn s t h
  have h2 := turn _ _ h1
  have h3 := turn _ _ h2
  intro i j
  cases s <;> cases t <;> cases i <;> cases j <;> simp_all

/-- At a localized preparation, a genuine joint constraint and invariance of
the two members' allowed outcomes under common reversal suffice when an opposed
outcome is available. Only the writer and original service run in the paid history. -/
theorem service_from_common_flip (p : V3) (x : St gTwo) (C : NNReal) (hC : 1 ≤ C)
    (present : x.1.1 (pairKey p) = true) (together : atMeeting p x.1.2)
    (flip : ∀ s t, outcomes p x s t → outcomes p x (!s) (!t))
    (opp : ∃ s, outcomes p x s (!s)) (proper : ∃ s t, ¬ outcomes p x s t) :
    Executes step (Word.single (writer p)) (mate p x) x ∧
    Executes step (pKeepTwo p).val.2 x (ServingMotion.finish x) ∧
    InClass C gTwo (mate p x) ⟨gTwo,writeServe p⟩ ∧
    resource gTwo ⟨gTwo,writeServe p⟩ = resource gTwo (pKeepTwo p).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,writeServe p⟩) = 3 := by
  obtain ⟨guard,shut⟩ := (held_opposition_iff _).mp ⟨opp,sharp_of_common_flip _ flip opp proper⟩
  exact service_on_any_sharp_meeting p x C hC present together guard shut

theorem common_flip_fails_at_three_corners (p : V3) :
    ¬ ∀ s t, outcomes p (mixedTarget p) s t → outcomes p (mixedTarget p) (!s) (!t) := by
  intro h
  have live : outcomes p (mixedTarget p) true true := (mixed_target_three_corners p true true).mpr (Or.inl rfl)
  have closed := (mixed_target_three_corners p false false).mp (h true true live)
  simp at closed

/-- The actual common-phase operation preserves each labelled outcome, including
the order of the two successive individual probes, at every phase. -/
theorem same_outcomes_at_every_phase (p : V3) (x : St gTwo) (s t : Bool) (n : Nat) :
    outcomes p (orbit n x) s t ↔ outcomes p x s t := by
  have once (z : St gTwo) : outcomes p (act knock z) s t ↔ outcomes p z s t := by
    let j := z.1.2 p p
    change APFPaper6.TiedGrid.canBe (turnJ j) (s,t) ↔ APFPaper6.TiedGrid.canBe j (s,t)
    unfold APFPaper6.TiedGrid.canBe
    cases s <;> simp [APFPaper6.TwoWays.firstOpen, APFPaper6.TwoWays.secondOpen,
      APFPaper6.TwoWays.gainFirst,turnJ,turn_eq_zero_iff,sideOpen_turn]
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact (ih (act knock x)).trans (once x)

/-- The actual square of the coupled grid knock cannot implement simultaneous
reversal of the two outcome labels on every preparation. -/
theorem no_universal_member_flip (p : V3) :
    ¬ ∀ (x : St gTwo) (s t : Bool), outcomes p x s t → outcomes p (orbit 2 x) (!s) (!t) := by
  intro h
  apply common_flip_fails_at_three_corners p
  intro s t hx
  exact (same_outcomes_at_every_phase p _ (!s) (!t) 2).mp (h _ s t hx)

/-- The original named singlet realizes both opposed outcomes and neither equal
outcome. This computes the source of simultaneous reversal in this instance. -/
theorem named_outcomes (p : V3) (s t : Bool) :
    outcomes p (occTwo p) s t ↔ t = !s := by
  change APFPaper6.TiedGrid.canBe (tiedAt p p p) (s,t) ↔ _
  simp only [tiedAt,onlyAtJ,true_and,if_true]
  cases s <;> cases t <;>
    simp [APFPaper6.TiedGrid.canBe,APFPaper6.TwoWays.firstOpen,APFPaper6.TwoWays.secondOpen,
      APFPaper6.TwoWays.gainFirst,APFPaper6.TwoWays.singlet,APFPaper6.MarkWorld.SideOpen]

theorem named_repair_by_member_reversal (p : V3) (C : NNReal) (hC : 1 ≤ C) :
    let x := occTwo p
    Executes step (Word.single (writer p)) (mate p x) x ∧
    Executes step (pKeepTwo p).val.2 x (ServingMotion.finish x) ∧
    InClass C gTwo (mate p x) ⟨gTwo,writeServe p⟩ ∧
    resource gTwo ⟨gTwo,writeServe p⟩ = resource gTwo (pKeepTwo p).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,writeServe p⟩) = 3 := by
  apply service_from_common_flip p _ C hC (decide_eq_true rfl)
  · change tiedAt p = onlyAtJ p p (tiedAt p p p)
    simp [tiedAt,onlyAtJ]
  · intro s t permitted
    apply (named_outcomes p _ _).mpr
    rw [(named_outcomes p s t).mp permitted]
  · exact ⟨true,(named_outcomes p _ _).mpr rfl⟩
  · exact ⟨true,true,fun h => Bool.noConfusion ((named_outcomes p _ _).mp h)⟩

#print axioms named_repair_by_member_reversal

#print axioms same_outcomes_at_every_phase
#print axioms no_universal_member_flip

#print axioms sharp_of_common_flip
#print axioms full_turn_forces_all
#print axioms service_from_common_flip
#print axioms common_flip_fails_at_three_corners
end APFOne.TurnWriter
