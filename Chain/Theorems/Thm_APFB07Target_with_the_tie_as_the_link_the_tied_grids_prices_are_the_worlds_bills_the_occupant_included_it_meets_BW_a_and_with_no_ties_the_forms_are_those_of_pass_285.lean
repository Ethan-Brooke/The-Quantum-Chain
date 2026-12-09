/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFB07Target_with_the_tie_as_the_link_the_tied_grids_prices_are_the_worlds_bills_the_occupant_included_it_meets_BW_a_and_with_no_ties_the_forms_are_those_of_pass_285
title: Option 2 with the tie as the link. With no ties the forms are those of pass 285; in the tied grid a family's price is the number of records it keeps, the world's bill for the untied story, the tied story and the occupant is the tied price of its family, and the grid meets BW (a); as bound it fails it; with ties only at joint places the occupant's family is not held
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The definition node APFB07Target_TheTieAsTheLinkAFamilyIsItsMembersAndItsTiesBWaCountsMembersAndTheTiedGridWithThePairsSidesAsItsTies.
 The forms of pass 285 (row 121). The tied grid's own source data and tie theorems (resource, story, storyUntied,
 keptP, pKeep). Rows 126 and 127. The RULING of 18:45 (option 2); the CORRECTION of 19:58 to pass 287. The author,
 20:18 Pacific: "Send it now and then get to work".
status: PROVED of the SUPPLIED forms and the SUPPLIED tied grid. Nothing is derived from the inputs. BW (b) and A2 are
 not attempted on the tied grid.
statement: in words.
 1 to 8. With no ties a family's price, admissibility, A2 and BW (a) are those of pass 285.
 9 and 10. In the tied grid each tie has its own record, and a family's price is the number of records it keeps,
    its members' and its ties'.
 11 to 14. The untied story keeps exactly its family's records (two members, no tie), the tied story exactly its
    family's (the same two members and one tie), and the occupant's protocol exactly its family's (no member and one
    tie). So the world's bill for each is the tied price of its family.
 15. Those prices are two, three and one.
 16. With the tie as the link, at capacity three or more, the tied grid meets BW (a): the same two members cost
     three tied and two untied.
 17. As bound, with the pair's sides counted as members and no ties, it fails BW (a).
 18 and 19. With ties only at the places where a family holds a side of each way, the occupant's family is not
     held, and the grid still meets BW (a).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFB07Target_TheTieAsTheLinkAFamilyIsItsMembersAndItsTiesBWaCountsMembersAndTheTiedGridWithThePairsSidesAsItsTies
import Theorems.Thm_APFPaper6_the_tie_as_a_word_its_record_its_bill_and_the_story_of_a_tied_pair
import Theorems.Thm_APFB07Target_the_tied_grid_as_bound_is_a_uniform_cost_world_and_fails_BW_a_and_under_option_2_its_pairs_record_is_the_link_and_it_meets_BW_a

set_option autoImplicit false

namespace APFB07Target
open APFPaper6.TurnRule3

variable {Cost : Type} [AddCommMonoid Cost] [LE Cost]

omit [AddCommMonoid Cost] [LE Cost] in
/-- 1. With no ties, a family's ties are none. -/
theorem noTies_ties_empty (I : Interface Cost) (T : Finset (noTies I).Tie) : T = ∅ :=
  Finset.eq_empty_of_isEmpty T

omit [LE Cost] in
/-- 2. So its price is its members' cost. -/
theorem noTies_tiedCost (I : Interface Cost) (f : Finset I.Dist × Finset (noTies I).Tie) :
    tiedCost (noTies I) f = cost I f.1 := by
  unfold tiedCost
  rw [noTies_ties_empty I f.2, Finset.sum_empty, add_zero]

omit [AddCommMonoid Cost] [LE Cost] in
/-- 3. It holds its ties. -/
theorem noTies_holds (I : Interface Cost) (f : Finset I.Dist × Finset (noTies I).Tie) : Holds (noTies I) f :=
  fun _ _ => trivial

omit [AddCommMonoid Cost] [LE Cost] in
/-- 4. It settles exactly the target when its members do. -/
theorem noTies_settles (I : Interface Cost) (f : Finset I.Dist × Finset (noTies I).Tie) :
    SettlesExactlyT (noTies I) f ↔ SettlesExactly I f.1 := by
  have h : ∀ s t, SameReadingsT (noTies I) f s t ↔ SameReadings I f.1 s t := by
    intro s t
    unfold SameReadingsT
    rw [noTies_ties_empty I f.2]
    simp only [Finset.notMem_empty, implies_true, and_true]
  simp only [SettlesExactlyT, SettlesExactly, h]

/-- 5. It is in capacity when its members are. -/
theorem noTies_inCapacity (I : Interface Cost) (f : Finset I.Dist × Finset (noTies I).Tie) :
    InCapacityT (noTies I) f ↔ InCapacity I f.1 := by
  simp only [InCapacityT, InCapacity, noTies_tiedCost]

/-- 6. It is admissible when its members are, as pass 285 reads it. -/
theorem noTies_admissible (I : Interface Cost) (f : Finset I.Dist × Finset (noTies I).Tie) :
    AdmissibleT (noTies I) f ↔ Admissible I f.1 := by
  simp only [AdmissibleT, Admissible, noTies_settles, noTies_inCapacity]
  exact ⟨fun h => h.2, fun h => ⟨noTies_holds I f, h⟩⟩

/-- 7. With no ties, A2 for such families is A2 of pass 285. -/
theorem noTies_a2 {ι : Type} (I : ι → Interface Cost) (realized : (i : ι) → Finset (I i).Dist) :
    A2Tied (fun i => noTies (I i)) (fun i => (realized i, ∅)) ↔ A2OverTargetFamilies I realized := by
  constructor
  · intro h i ⟨F, hF⟩
    obtain ⟨h1, h2⟩ := h i ⟨(F, ∅), (noTies_admissible (I i) (F, ∅)).2 hF⟩
    refine ⟨(noTies_admissible (I i) _).1 h1, fun G hG => ?_⟩
    have := h2 (G, ∅) ((noTies_admissible (I i) (G, ∅)).2 hG)
    dsimp only at this
    rwa [noTies_tiedCost, noTies_tiedCost] at this
  · intro h i ⟨f, hf⟩
    obtain ⟨h1, h2⟩ := h i ⟨f.1, (noTies_admissible (I i) f).1 hf⟩
    refine ⟨(noTies_admissible (I i) _).2 h1, fun g hg => ?_⟩
    dsimp only
    rw [noTies_tiedCost, noTies_tiedCost]
    exact h2 g.1 ((noTies_admissible (I i) g).1 hg)

/-- 8. With no ties, BW (a) for such families is BW (a) of pass 285. -/
theorem noTies_bw_a {ι : Type} (I : ι → Interface Cost) :
    NotEveryEqualSizeTieT (fun i => noTies (I i)) ↔ NotEveryEqualSizeTie I := by
  constructor
  · rintro ⟨i, f, g, -, -, hf, hg, hc, hne⟩
    refine ⟨i, f.1, g.1, (noTies_inCapacity (I i) f).1 hf, (noTies_inCapacity (I i) g).1 hg, hc, ?_⟩
    rwa [noTies_tiedCost, noTies_tiedCost] at hne
  · rintro ⟨i, F, G, hF, hG, hc, hne⟩
    refine ⟨i, (F, ∅), (G, ∅), noTies_holds _ _, noTies_holds _ _, (noTies_inCapacity (I i) (F, ∅)).2 hF,
      (noTies_inCapacity (I i) (G, ∅)).2 hG, hc, ?_⟩
    rwa [noTies_tiedCost, noTies_tiedCost]

/-- 9. Each tie has its own record. -/
theorem tie_records_card (ct : APFPaper6.TiedGrid.Ctx) (T : Finset (V3 × Bool)) : (tieRecs ct T).card = T.card := by
  unfold tieRecs
  apply Finset.card_image_of_injective
  rintro ⟨p, u⟩ ⟨p', u'⟩ h
  simp only [APFPaper6.TiedGrid.pairRec, Sum.inr.injEq, Prod.mk.injEq] at h
  obtain ⟨hp, -, -, hu⟩ := h
  subst hp; subst hu; rfl

/-- 10. In the tied grid a family's price is the number of records it keeps: its members' and its ties'. -/
theorem the_tied_price_is_the_records_kept (cm ct : APFPaper6.TiedGrid.Ctx) (C : ℕ)
    (f : Finset (Bool × V3 × Bool) × Finset (V3 × Bool)) :
    tiedCost (tiedGridT cm ct C) f = (tiedMemberRecs cm f.1 ∪ tieRecs ct f.2).card := by
  rw [Finset.card_union_of_disjoint, tied_member_records_card, tie_records_card]
  · unfold tiedCost cost
    simp
  · rw [Finset.disjoint_left]
    intro r hr hr'
    unfold tiedMemberRecs at hr
    unfold tieRecs at hr'
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨p, -, hp⟩ := Finset.mem_image.1 hr'
    simp [APFPaper6.TiedGrid.wayRec, APFPaper6.TiedGrid.pairRec] at hp

/-- 11. The untied story keeps exactly the records of its family: two members, no tie. -/
theorem the_untied_story_keeps_its_familys_records (c : APFPaper6.TiedGrid.Ctx) (p : V3) (s : Bool) (q : V3)
    (t : Bool) :
    APFPaper6.TiedGrid.resource c (APFPaper6.TiedGrid.storyUntied c p s q t) =
      tiedMemberRecs (c.1 + 1, c.2 + 1) {(true, p, s), (false, q, t)} ∪ tieRecs c ∅ := by
  have h : APFPaper6.TiedGrid.resource c (APFPaper6.TiedGrid.storyUntied c p s q t) =
      {APFPaper6.TiedGrid.wayRec true (c.1 + 1, c.2 + 1) p s, APFPaper6.TiedGrid.wayRec false (c.1 + 1, c.2 + 1) q t} := by
    simp [APFPaper6.TiedGrid.resource, APFPaper6.TiedGrid.storyUntied, APFPaper1.Continuation.keptByFragments,
      APFPaper6.TiedGrid.keptFrag, APFPaper6.TiedGrid.kf]
  rw [h]
  simp [tiedMemberRecs, tieRecs]

/-- 12. The tied story keeps exactly the records of its family: the same two members and one tie. -/
theorem the_tied_story_keeps_its_familys_records (c : APFPaper6.TiedGrid.Ctx) (p0 : V3) (u : Bool) (p : V3)
    (s : Bool) (q : V3) (t : Bool) :
    APFPaper6.TiedGrid.resource c (APFPaper6.TiedGrid.story c p0 u p s q t) =
      tiedMemberRecs (c.1 + 1, c.2 + 1) {(true, p, s), (false, q, t)} ∪ tieRecs c {(p0, u)} := by
  have h : APFPaper6.TiedGrid.resource c (APFPaper6.TiedGrid.story c p0 u p s q t) =
      {APFPaper6.TiedGrid.wayRec true (c.1 + 1, c.2 + 1) p s, APFPaper6.TiedGrid.pairRec c p0 u,
        APFPaper6.TiedGrid.wayRec false (c.1 + 1, c.2 + 1) q t} := by
    simp [APFPaper6.TiedGrid.resource, APFPaper6.TiedGrid.story, APFPaper1.Continuation.keptByFragments,
      APFPaper6.TiedGrid.keptFrag, APFPaper6.TiedGrid.kf]
  rw [h]
  ext r
  simp [tiedMemberRecs, tieRecs]
  tauto

/-- 13. The occupant's protocol keeps exactly the records of its family: no member and one tie. -/
theorem the_occupant_keeps_its_familys_records (p0 : V3) :
    APFPaper6.TiedGrid.keptP (0, 0) (APFPaper6.TiedGrid.pKeep p0) = tiedMemberRecs (0, 0) ∅ ∪ tieRecs (0, 0) {(p0, false)} := by
  simp [APFPaper6.TiedGrid.keptP, APFPaper6.TiedGrid.pKeep, APFPaper6.TiedGrid.pRead, APFPaper6.TiedGrid.rdFr,
    APFPaper1.Continuation.keptByFragments, APFPaper6.TiedGrid.keptFrag, APFPaper6.TiedGrid.kf, tiedMemberRecs, tieRecs]

/-- 14. So the world's bill for each is the tied price of its family. -/
theorem the_bills_are_the_tied_prices (c : APFPaper6.TiedGrid.Ctx) (C : ℕ) (p0 : V3) (u : Bool) (p : V3) (s : Bool)
    (q : V3) (t : Bool) :
    (APFPaper6.TiedGrid.resource c (APFPaper6.TiedGrid.storyUntied c p s q t)).card =
        tiedCost (tiedGridT (c.1 + 1, c.2 + 1) c C) ({(true, p, s), (false, q, t)}, ∅) ∧
      (APFPaper6.TiedGrid.resource c (APFPaper6.TiedGrid.story c p0 u p s q t)).card =
        tiedCost (tiedGridT (c.1 + 1, c.2 + 1) c C) ({(true, p, s), (false, q, t)}, {(p0, u)}) ∧
      (APFPaper6.TiedGrid.keptP (0, 0) (APFPaper6.TiedGrid.pKeep p0)).card =
        tiedCost (tiedGridT (0, 0) (0, 0) C) (∅, {(p0, false)}) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [the_untied_story_keeps_its_familys_records, the_tied_price_is_the_records_kept]
  · rw [the_tied_story_keeps_its_familys_records, the_tied_price_is_the_records_kept]
  · rw [the_occupant_keeps_its_familys_records, the_tied_price_is_the_records_kept]

/-- 15. The prices: two, three and one. -/
theorem the_three_prices (cm ct : APFPaper6.TiedGrid.Ctx) (C : ℕ) (p0 : V3) (u : Bool) (p : V3) (s : Bool)
    (q : V3) (t : Bool) :
    tiedCost (tiedGridT cm ct C) ({(true, p, s), (false, q, t)}, ∅) = 2 ∧
      tiedCost (tiedGridT cm ct C) ({(true, p, s), (false, q, t)}, {(p0, u)}) = 3 ∧
        tiedCost (tiedGridT cm ct C) (∅, {(p0, u)}) = 1 := by
  have h2 : ({(true, p, s), (false, q, t)} : Finset (Bool × V3 × Bool)).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  refine ⟨?_, ?_, ?_⟩ <;> unfold tiedCost cost <;> simp [h2]

/-- 16. With the tie as the link the tied grid meets BW (a): the same two members cost three tied and two untied. -/
theorem under_option_2_with_the_tie_as_the_link_the_tied_grid_meets_bw_a (cm ct : APFPaper6.TiedGrid.Ctx) (C : ℕ)
    (hC : 3 ≤ C) (p0 : V3) :
    NotEveryEqualSizeTieT (fun _ : Unit => tiedGridT cm ct C) := by
  obtain ⟨h2, h3, -⟩ := the_three_prices cm ct C p0 false p0 false p0 false
  refine ⟨(), ({(true, p0, false), (false, p0, false)}, {(p0, false)}), ({(true, p0, false), (false, p0, false)}, ∅),
    fun _ _ => trivial, fun _ _ => trivial, ⟨fun _ _ => le_refl _, ?_⟩, ⟨fun _ _ => le_refl _, ?_⟩, rfl, ?_⟩
  · show tiedCost (tiedGridT cm ct C) _ ≤ C
    rw [h3]; exact hC
  · show tiedCost (tiedGridT cm ct C) _ ≤ C
    rw [h2]; omega
  · show tiedCost (tiedGridT cm ct C) _ ≠ tiedCost (tiedGridT cm ct C) _
    rw [h3, h2]; decide

/-- 17. As bound, with the pair's sides as members and no ties, it fails BW (a). -/
theorem as_bound_with_no_ties_the_tied_grid_fails_bw_a (c : APFPaper6.TiedGrid.Ctx) (C : ℕ) :
    ¬ NotEveryEqualSizeTieT (fun _ : Unit => noTies (tiedAsBound c C).toInterface) := by
  rw [noTies_bw_a]
  intro h
  have := the_tied_grid_as_bound_fails_bw_a c C
  apply this
  obtain ⟨i, F, G, hF, hG, hc, hne⟩ := h
  refine ⟨i, F, G, ⟨hF.1, ?_⟩, ⟨hG.1, ?_⟩, hc, ?_⟩
  · simpa [linkedCost_of_no_link] using hF.2
  · simpa [linkedCost_of_no_link] using hG.2
  · simpa [linkedCost_of_no_link] using hne

/-- 18. With ties only at joint places, the occupant's family is not held. -/
theorem with_ties_only_at_joint_places_the_occupants_family_is_not_held (cm ct : APFPaper6.TiedGrid.Ctx) (C : ℕ)
    (p0 : V3) : ¬ Holds (tiedGridJoint cm ct C) (∅, {(p0, false)}) := by
  intro h
  have := h (p0, false) (Finset.mem_singleton_self _)
  simp [tiedGridJoint, jointPlaces] at this

/-- 19. With ties only at joint places, the tied grid still meets BW (a). -/
theorem with_ties_only_at_joint_places_the_tied_grid_still_meets_bw_a (cm ct : APFPaper6.TiedGrid.Ctx) (C : ℕ)
    (hC : 3 ≤ C) (p0 : V3) :
    NotEveryEqualSizeTieT (fun _ : Unit => tiedGridJoint cm ct C) := by
  obtain ⟨h2, h3, -⟩ := the_three_prices cm ct C p0 false p0 false p0 false
  have hj : p0 ∈ jointPlaces ({(true, p0, false), (false, p0, false)} : Finset (Bool × V3 × Bool)) := by
    simp [jointPlaces]
  refine ⟨(), ({(true, p0, false), (false, p0, false)}, {(p0, false)}), ({(true, p0, false), (false, p0, false)}, ∅),
    ?_, fun _ h => absurd h (Finset.notMem_empty _), ⟨fun _ _ => le_refl _, ?_⟩, ⟨fun _ _ => le_refl _, ?_⟩, rfl, ?_⟩
  · intro v hv
    rw [Finset.mem_singleton] at hv
    subst hv
    exact hj
  · show tiedCost (tiedGridT cm ct C) _ ≤ C
    rw [h3]; exact hC
  · show tiedCost (tiedGridT cm ct C) _ ≤ C
    rw [h2]; omega
  · show tiedCost (tiedGridT cm ct C) _ ≠ tiedCost (tiedGridT cm ct C) _
    rw [h3, h2]; decide

end APFB07Target
