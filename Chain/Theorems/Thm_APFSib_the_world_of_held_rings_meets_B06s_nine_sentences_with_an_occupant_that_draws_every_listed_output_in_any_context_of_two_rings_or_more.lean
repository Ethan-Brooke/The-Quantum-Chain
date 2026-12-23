/-
name: APFSib_the_world_of_held_rings_meets_B06s_nine_sentences_with_an_occupant_that_draws_every_listed_output_in_any_context_of_two_rings_or_more
title: The world of held rings meets B06's nine sentences, with an occupant that draws every listed output, in any context of two rings or more
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research (MSG Sib 656 and 657), 21 December 2026, 22:21 and 22:29 Pacific; research, carried under record 196.
 Definitions are placed apart from theorems. One bound name, a capital letter that the gate keeps apart, is written Un.
 No statement is changed otherwise.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Each context is held rings, and no record tells the common knock.
 2. The occupant carries everything its context distinguishes, and is irreducibly joint as ruled. Its whole protocol draws every listed
    output, and costs 2 g epsilon.
 3. In any context of two rings or more, all nine sentences of B06 hold at once.
 4. The former last sentence of B06 holds there too: a process that keeps no record changes nothing that is recorded.
note: It shows that the conditions can all be met together. It does not show that they must be. One of three parts of the one source file HeldRingWorld, set apart because its later definitions use its earlier theorems. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_WhereTheOccupantOfTheWorldOfHeldRingsSitsWhatItCarriesAndItsWholeProtocol
import Theorems.Thm_APFSib_in_the_world_of_held_rings_every_combination_of_sides_of_the_listed_outputs_is_held_by_some_state_and_a_word_draws_a_distinction_exactly_when_it_draws_its_output
import Definitions.Def_APFSib_TheListOfTheWorldOfHeldRingsItsTasksItsProtocolsAndItsIrreduciblyJointAlignments

set_option autoImplicit false

namespace APFSib.HeldRingWorld

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish

variable (eps : NNReal) (C : ℕ → NNReal)

variable (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

/-- Each context of this world is held rings, and no record tells the common knock. -/
theorem each_context_is_held_rings (g : ℕ) :
    IsHeldRings (Ct eps C g) (D eps C hC g) (Prod.fst : St g → Outs (g + 1)) where
  told x y h t ht := by
    obtain ⟨o, rfl⟩ := ht
    show readAgainst x.1 o = readAgainst y.1 o
    rw [h]
  common x := ⟨(cknock x.1, x.2), rfl, the_common_knock_is_not_told eps C g x⟩

theorem draws_exactly {g : ℕ} (S : Finset (Tk eps C hC g)) :
    DrawsExactly (kept g) (sufficient eps C hC g) (uses eps C hC g) (fun _ => True)
      (pr g (drawAll (S.image (nm eps C hC)).toList)) S := by
  have e : drawn (drawAll (S.image (nm eps C hC)).toList) = S.image (nm eps C hC) := by
    rw [drawn_drawAll, Finset.toList_toFinset]
  refine ⟨fun t ht => (draws_iff eps C hC _ t).2 ?_, fun t _ h => ?_⟩
  · show nm eps C hC t ∈ drawn (drawAll _)
    rw [e]; exact Finset.mem_image_of_mem _ ht
  · have := (draws_iff eps C hC _ t).1 h
    change nm eps C hC t ∈ drawn (drawAll _) at this
    rw [e] at this
    obtain ⟨u, hu, eu⟩ := Finset.mem_image.1 this
    exact nm_injective eps C hC eu ▸ hu

theorem the_occupant_draws_its_family (g : ℕ) :
    DrawsExactly (kept g) (sufficient eps C hC g) (uses eps C hC g) (fun _ => True) (whole g)
      (occupant eps C hC g).carried := by
  refine ⟨fun t _ => (draws_iff eps C hC _ t).2 ?_, fun t _ _ => ?_⟩
  · show nm eps C hC t ∈ drawn (drawAll _)
    rw [drawn_drawAll, Finset.toList_toFinset]; exact Finset.mem_univ _
  · exact Finset.mem_image.2 ⟨nm eps C hC t, Finset.mem_univ _, tk_nm eps C hC t⟩

/-- **The bill of the whole reading:** `epsilon` for each of the `2 g` outputs, and nothing else. -/
theorem the_whole_reading_costs_two_epsilon_a_ring (g : ℕ) :
    calibration eps g (resource g (whole g).val) = eps * (2 * g : ℕ) := by
  rw [bill]
  show eps * ((drawn (drawAll _)).card : NNReal) = _
  rw [drawn_drawAll, Finset.toList_toFinset, Finset.card_univ]
  simp [mul_comm]

include hC in
/-- The whole reading can follow where the occupant sits. -/
theorem the_whole_reading_can_follow (g : ℕ) : Ct eps C g (seat g) (whole g).val := by
  obtain ⟨y, hy, _⟩ := drawAll_runs (Finset.univ : Finset (Rd g)).toList (seat g)
    (fun o _ => congrFun (every_combination_is_held fun _ => true) o)
  exact ⟨⟨y, hy⟩, by rw [the_whole_reading_costs_two_epsilon_a_ring]; exact hC g⟩

theorem an_output_reads_both_ways {g : ℕ} (o : Rd g) :
    ∃ x x' : St g, (tk eps C hC g o).1 (APFB01.physicalClass _ x) ≠ (tk eps C hC g o).1 (APFB01.physicalClass _ x') :=
  ⟨(place fun _ => true, ∅), (place fun _ => false, ∅), by simp [tk_reads, every_combination_is_held]⟩

theorem the_occupant_is_irreducibly_joint (g : ℕ) (hg : 1 ≤ g) :
    (⟨g, occupant eps C hC g⟩ : Sigma fun g => OriginalAlignment (Ct eps C g) (D eps C hC g)) ∈ actualJoint eps C hC := by
  refine ⟨⟨tk eps C hC g (⟨0, hg⟩, false), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, fun t ht => ?_⟩
  obtain ⟨o, _, rfl⟩ := Finset.mem_image.1 ht
  exact whatever_is_drawn_is_irreducibly_joint (each_context_is_held_rings eps C hC g) (occupant eps C hC g) _ ht
    (an_output_reads_both_ways eps C hC o)

theorem sentences_1_to_4 (g : ℕ) (hg : 1 ≤ g) :
    Sentences1To4 step resource (calibration eps) C (D eps C hC) protocols (J eps C hC) (actualJoint eps C hC)
      ⟨g, occupant eps C hC g⟩ (whole g) := by
  have hJ : whole g ∈ J eps C hC g (occupant eps C hC g).carried := (the_occupant_draws_its_family eps C hC g).1
  refine ⟨the_occupant_is_irreducibly_joint eps C hC g hg, (the_occupant_is_irreducibly_joint eps C hC g hg).1, ?_, hJ,
    seat g, the_whole_reading_can_follow eps C hC g⟩
  refine le_trans (sInf_le ⟨whole g, hJ, rfl⟩) ?_
  exact ENNReal.coe_le_coe.2 (by rw [the_whole_reading_costs_two_epsilon_a_ring]; exact hC g)

theorem sentence_9 (g : ℕ) :
    Sentence9 (Record := Rec) step resource (calibration eps) C (D eps C hC) protocols keptFrag (sufficient eps C hC)
      (uses eps C hC) (fun _ _ => True) ⟨g, occupant eps C hC g⟩ (whole g) :=
  ⟨the_occupant_draws_its_family eps C hC g, fun S _ => ⟨_, draws_exactly eps C hC S⟩⟩

/-- **1. This world meets B06's nine sentences,** with the occupant in any context of two rings or more. -/
theorem this_world_meets_B06 (heps : 0 < eps) (g : ℕ) (hg : 1 ≤ g) :
    Sentences1To9 (Record := Rec) step resource (calibration eps) C (D eps C hC) protocols (J eps C hC)
      (actualJoint eps C hC) keptFrag (sufficient eps C hC) (uses eps C hC) (fun _ _ => True) (fun _ => (eps : ℝ)) := by
  refine ⟨⟨⟨g, occupant eps C hC g⟩, whole g, sentences_1_to_4 eps C hC g hg, sentence_9 eps C hC g⟩, ?_, ?_, ?_, ?_⟩
  · intro g
    refine ⟨fun t => {recOf (nm eps C hC t)}, fun p t => (draws_iff eps C hC p t).trans ?_⟩
    rw [Set.singleton_subset_iff]; exact (kept_iff p _).symm
  · intro g p r hr
    have hr' : r ∈ (↑(keptByFragments (Rec := Rec) keptFrag g p.val.2) : Set (ℕ × Bool)) := hr
    rw [kept_is_drawn, Finset.mem_coe, Finset.mem_image] at hr'
    obtain ⟨o, ho, rfl⟩ := hr'
    have nt := nm_tk eps C hC o
    refine ⟨{tk eps C hC g o}, Finset.singleton_nonempty _, fun _ _ => trivial, fun t ht => ?_, fun q hq => ?_⟩
    · rw [Finset.mem_singleton.1 ht]; exact (draws_iff eps C hC p _).2 (by rw [nt]; exact ho)
    · have := (draws_iff eps C hC q _).1 (hq _ (Finset.mem_singleton_self _))
      rw [nt] at this
      exact (kept_iff q o).2 this
  · intro g
    refine ⟨by exact_mod_cast heps, fun w => ?_⟩
    rw [bill, kept_is_drawn, Finset.card_image_of_injective _ recOf_injective]
    push_cast; rfl
  · intro g
    have := draws_exactly eps C hC (∅ : Finset (Tk eps C hC g))
    exact ⟨_, this⟩

theorem what_is_drawn_stays : ∀ {g h : ℕ} (w : Word Fr g h) (x : St g) (y : St h) (e : g = h), Executes step w x y →
    ∀ o, o ∈ drawn w ∨ o ∈ x.2 → (e ▸ o) ∈ y.2
  | _, _, Word.nil _, x, y, e, hw, o, ho => by
      have hw : x = y := hw
      subst hw
      simpa [drawn] using ho
  | _, _, Word.cons (Fr.hold h) w, x, y, e, hx, o, ho => by
      obtain ⟨z, ⟨hz, _⟩, hw⟩ := hx
      refine what_is_drawn_stays w z y e hw o ?_
      rw [hz]; exact ho
  | _, _, Word.cons (Fr.draw q) w, x, y, e, hx, o, ho => by
      obtain ⟨z, ⟨hz, _⟩, hw⟩ := hx
      refine what_is_drawn_stays w z y e hw o ?_
      rw [hz]
      simp only [drawn, Finset.mem_insert] at ho ⊢
      tauto

theorem a_word_that_draws_nothing_changes_no_kept_reading : ∀ {g h : ℕ} (w : Word Fr g h) (x : St g) (y : St h)
    (e : g = h), drawn w = ∅ → Executes step w x y → ∀ o ∈ x.2, readAgainst y.1 (e ▸ o) = readAgainst x.1 o
  | _, _, Word.nil _, x, y, e, _, hw, o, _ => by
      have hw : x = y := hw
      subst hw; rfl
  | _, _, Word.cons (Fr.hold h) w, x, y, e, hd, hx, o, ho => by
      obtain ⟨z, ⟨hz, hk⟩, hw⟩ := hx
      rw [a_word_that_draws_nothing_changes_no_kept_reading w z y e hd hw o (by rw [hz]; exact ho)]
      exact hk o ho
  | _, _, Word.cons (Fr.draw q) w, x, y, e, hd, _, o, _ => by
      exact absurd hd (by simp [drawn])

/-- **2. And a process that keeps no record changes nothing that is recorded,** the sentence that is now derived. -/
theorem this_world_meets_the_former_last_sentence :
    Sentence10 (Record := Rec) step resource (calibration eps) C (D eps C hC) protocols keptFrag (sufficient eps C hC)
      (uses eps C hC) := by
  rintro g V W x₀ x y hV hk hW t ⟨⟨q, hq⟩, hrec⟩
  have h1 : recOf (nm eps C hC t) ∈ itsRecord (kept g) (sufficient eps C hC g) (uses eps C hC g) t := fun p hp =>
    (kept_iff p _).2 ((draws_iff eps C hC p t).1 hp)
  have h2 : recOf (nm eps C hC t) ∈ keptByFragments (Rec := Rec) keptFrag g V := Finset.mem_coe.1 (hrec h1)
  rw [kept_is_drawn, Finset.mem_image] at h2
  obtain ⟨o, ho, e⟩ := h2
  have ho : nm eps C hC t ∈ drawn V := recOf_injective e ▸ ho
  have hx := what_is_drawn_stays V x₀ x rfl hV _ (Or.inl ho)
  have hW0 : drawn W = ∅ := by
    rw [kept_is_drawn] at hk; exact Finset.image_eq_empty.1 hk
  have := a_word_that_draws_nothing_changes_no_kept_reading W x y rfl hW0 hW _ hx
  rw [← tk_nm eps C hC t]
  exact this

end APFSib.HeldRingWorld
