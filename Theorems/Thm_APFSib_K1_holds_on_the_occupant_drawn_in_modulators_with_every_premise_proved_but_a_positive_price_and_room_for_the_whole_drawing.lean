/-
name: APFSib_K1_holds_on_the_occupant_drawn_in_modulators_with_every_premise_proved_but_a_positive_price_and_room_for_the_whole_drawing
title: K1 holds on the occupant drawn in modulators, with every premise proved but a positive price and room for the whole drawing
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 2026-12-23, on the author's "You take 8" (22:00) and record 278 (22:58). After Sib's trial of 22:14 (MSG 687) and Auditor 318 and 319. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. sentence_5F to sentence_9F, with sentences_1_to_4F: its data meet B06's sentences 1 to 9, for one ring or more read against ring 0.
 2. K1_on_any_rings: K1 of the forms holds there, whatever its rings are made of, and with the rule for what follows a kept record left open.
note: The scope, in the words the author approved (record 278, Auditor 318): "We work in a fragment built from Spencer-Brown's eight-mark modulators. At each occupied width we put
 the data rings beside a reference ring, start them settled and let each settle again after crossing its input. We read gates 3 and 7 against the reference. We use the holds of
 record 193 and the admission and price conditions of B06. This describes the example we use. We make no claim that every context or link has this form."
 The price is positive, and the context has room for the whole service: a record for each of the 2g listed outputs, 2g times epsilon at most C(g), at every width g.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheOccupantDrawnInModulatorsItsListOfOutputsReadAgainstTheReferenceItsTasksItsProtocolsAndWhatK1SaysOfIt

set_option autoImplicit false

namespace APFSib.OnMarks

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.OfTheForms APFBuilder.AnyObject APFBuilder.StatesAsForms APFBuilder.AnyRule LawsOfForm

open APFBuilder.K1Closed APFBuilder.K1Families APFSib.K1Experiments APFAuditor.Direct279 APFAuditor.List273 APFBuilder.K1Bound APFSib.K1sTableOfOwnRecords APFSib.K1FromTheTable

local notation "drawnBy" => APFSib.HeldRingWorld.drawn

section Any

variable (m : Made)

theorem tkF_reads (g : ℕ) (o : Rd g) (x : StM m g) : (tkF m g o).1 (drawn (ringsAt m g) x) = readAgainst (m.outs g x.1) o := rfl

theorem tkF_injective (g : ℕ) : Function.Injective (tkF m g) := by
  intro o o' h
  by_contra hne
  obtain ⟨x, _, hx⟩ := every_combination m g (fun p => decide (p = o))
  have := congrArg (fun t : TaskOn (DF m g) => t.1 (drawn (ringsAt m g) (x, ∅))) h
  simp only [tkF_reads, hx] at this
  simp [Ne.symm hne] at this

theorem tkF_nmF {g : ℕ} (t : TaskOn (DF m g)) : tkF m g (nmF m t) = t := Subtype.ext (Classical.choose_spec t.2)

theorem nmF_tkF {g : ℕ} (o : Rd g) : nmF m (tkF m g o) = o := tkF_injective m g (tkF_nmF m _)

theorem nmF_injective {g : ℕ} : Function.Injective (nmF m (g := g)) := fun t t' h => by rw [← tkF_nmF m t, ← tkF_nmF m t', h]

theorem drawsF_iff {g : ℕ} (p : Pr g) (t : TaskOn (DF m g)) :
    (∃ s : Set (Rec g), s ⊆ kept g p ∧ sufficientF m g p s t ∧ usesF m g p t s) ↔ nmF m t ∈ drawnBy p.val.2 := by
  rw [← kept_iff]
  constructor
  · rintro ⟨s, h, h', _⟩; exact h h'
  · intro h; exact ⟨{recOf (nmF m t)}, by simpa using h, rfl, rfl⟩

theorem none_left_out (g : ℕ) (t : TaskOn (DF m g)) : t ∈ (occupantF m g).carried :=
  Finset.mem_image.2 ⟨nmF m t, Finset.mem_univ _, tkF_nmF m t⟩

theorem drawsF_exactly {g : ℕ} (S : Finset (TaskOn (DF m g))) :
    DrawsExactly (kept g) (sufficientF m g) (usesF m g) (fun _ => True) (pr g (drawAll (S.image (nmF m)).toList)) S := by
  have e : drawnBy (drawAll (S.image (nmF m)).toList) = S.image (nmF m) := by rw [drawn_drawAll, Finset.toList_toFinset]
  refine ⟨fun t ht => (drawsF_iff m _ t).2 ?_, fun t _ h => ?_⟩
  · show nmF m t ∈ drawnBy (drawAll _)
    rw [e]; exact Finset.mem_image_of_mem _ ht
  · have := (drawsF_iff m _ t).1 h
    change nmF m t ∈ drawnBy (drawAll _) at this
    rw [e] at this
    obtain ⟨u, hu, eu⟩ := Finset.mem_image.1 this
    exact nmF_injective m eu ▸ hu

theorem it_draws_its_family (g : ℕ) :
    DrawsExactly (kept g) (sufficientF m g) (usesF m g) (fun _ => True) (whole g) (occupantF m g).carried := by
  refine ⟨fun t _ => (drawsF_iff m _ t).2 ?_, fun t _ _ => none_left_out m g t⟩
  show nmF m t ∈ drawnBy (drawAll _)
  rw [drawn_drawAll, Finset.toList_toFinset]; exact Finset.mem_univ _

/-- its two knocks: some state has all its rings knocked twice, so every output reads the other way, and what is carried reads as it did -/
theorem it_is_irreducibly_joint (g : ℕ) (hg : 1 ≤ g) : (⟨g, occupantF m g⟩ : Sigma fun g => AlignmentOn (DF m g)) ∈ actualJointF m := by
  refine ⟨⟨tkF m g (⟨0, hg⟩, false), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, fun t ht => ?_⟩
  obtain ⟨o, _, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨x0, _, hx⟩ := every_combination m g fun _ => true
  obtain ⟨y, _, hy⟩ := every_combination m g fun _ => false
  let x : StM m g := (x0, ∅)
  have carried : ∀ z : StM m g, readAgainst (m.outs g z.1) = (fun _ => true) →
      z ∈ allowed (fun (t : TaskOn (DF m g)) x => t.1 (drawn (ringsAt m g) x) = true) (occupantF m g).carried := fun z hz s hs => by
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hs
    show readAgainst (m.outs g z.1) q = true
    rw [hz]
  refine ⟨fun a b e => ?_, ⟨x, (y, ∅), by simp [tkF_reads, x, hx, hy]⟩, ⟨true, ⟨x, carried _ hx⟩, fun z hz => hz _ ht⟩, fun p _ => ?_⟩
  · show readAgainst (m.outs g a.1) o = readAgainst (m.outs g b.1) o
    rw [show m.outs g a.1 = m.outs g b.1 from funext fun p => e p (Finset.mem_univ p)]
  · -- all its rings knocked twice: every output is turned over, and nothing carried reads otherwise
    let y' : StM m g := (m.act g (commonHold (g + 1)) (m.act g (commonHold (g + 1)) x.1), ∅)
    have oy : m.outs g y'.1 = cknock^[2] (m.outs g x.1) := by
      show m.outs g (m.act g (commonHold (g + 1)) (m.act g (commonHold (g + 1)) x.1)) = _
      rw [m.acts, m.acts, the_common_hold_is_the_common_knock, the_common_hold_is_the_common_knock]; rfl
    have hy' : readAgainst (m.outs g y'.1) = fun _ => true := by rw [oy, reading_after_any_common_knocks]; exact hx
    have flip : m.outs g y'.1 p = !m.outs g x.1 p := by rw [oy]; exact two_common_knocks_turn_every_output_over (m.outs g x.1) p
    cases e : m.outs g x.1 p
    · exact ⟨⟨y', carried _ hy', by show m.outs g y'.1 p = true; simp [flip, e]⟩, ⟨x, carried _ hx, e⟩⟩
    · exact ⟨⟨x, carried _ hx, e⟩, ⟨y', carried _ hy', by show m.outs g y'.1 p = false; simp [flip, e]⟩⟩

variable (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

include hC in
theorem the_whole_drawing_follows [ru : AfterARecord] (g : ℕ) : CtAny m eps C g (seatM m g) (whole g).val := by
  obtain ⟨y, hy, _⟩ := APFBuilder.AnyRule.drawings_run m (Finset.univ : Finset (Rd g)).toList (seatM m g) (fun o _ => seatM_reads m g o)
  exact ⟨⟨y, hy⟩, by rw [the_whole_reading_costs_two_epsilon_a_ring]; exact hC g⟩

include hC in
theorem sentences_1_to_4F [ru : AfterARecord] (g : ℕ) (hg : 1 ≤ g) :
    APFBuilder.AnyObject.Sentences1To4 (stepAny m) resource (calibration eps) C (DF m) protocols (JF m) (actualJointF m) ⟨g, occupantF m g⟩ (whole g) := by
  have hJ : whole g ∈ JF m g (occupantF m g).carried := (it_draws_its_family m g).1
  refine ⟨it_is_irreducibly_joint m g hg, (it_is_irreducibly_joint m g hg).1, ?_, hJ, seatM m g, the_whole_drawing_follows m eps C hC g⟩
  refine le_trans (sInf_le ⟨whole g, hJ, rfl⟩) ?_
  exact ENNReal.coe_le_coe.2 (by rw [the_whole_reading_costs_two_epsilon_a_ring]; exact hC g)

theorem sentence_5F : APFBuilder.AnyObject.Sentence5 (DF m) protocols keptFrag (sufficientF m) (usesF m) := fun g => by
  refine ⟨fun t => {recOf (nmF m t)}, fun p t => (drawsF_iff m p t).trans ?_⟩
  rw [Set.singleton_subset_iff]; exact (kept_iff p _).symm

theorem sentence_6F : APFBuilder.AnyObject.Sentence6 (DF m) protocols keptFrag (sufficientF m) (usesF m) (fun _ _ => True) := by
  intro g p r hr
  have hr' : r ∈ (↑(keptByFragments (Rec := Rec) keptFrag g p.val.2) : Set (ℕ × Bool)) := hr
  rw [kept_is_drawn, Finset.mem_coe, Finset.mem_image] at hr'
  obtain ⟨o, ho, rfl⟩ := hr'
  have nt := nmF_tkF m o
  refine ⟨{tkF m g o}, Finset.singleton_nonempty _, fun _ _ => trivial, fun t ht => ?_, fun q hq => ?_⟩
  · rw [Finset.mem_singleton.1 ht]; exact (drawsF_iff m p _).2 (by rw [nt]; exact ho)
  · have := (drawsF_iff m q _).1 (hq _ (Finset.mem_singleton_self _))
    rw [nt] at this
    exact (kept_iff q o).2 this

theorem sentence_7F (heps : 0 < eps) : Sentence7 resource (calibration eps) keptFrag (fun _ => (eps : ℝ)) := by
  intro g
  refine ⟨by exact_mod_cast heps, fun w => ?_⟩
  rw [bill, kept_is_drawn, Finset.card_image_of_injective _ recOf_injective]
  push_cast; rfl

theorem sentence_8F : APFBuilder.AnyObject.Sentence8 (DF m) protocols keptFrag (sufficientF m) (usesF m) (fun _ _ => True) := fun g =>
  ⟨_, drawsF_exactly m (∅ : Finset (TaskOn (DF m g)))⟩

theorem sentence_9F (g : ℕ) :
    APFBuilder.AnyObject.Sentence9 (DF m) protocols keptFrag (sufficientF m) (usesF m) (fun _ _ => True) ⟨g, occupantF m g⟩ (whole g) :=
  ⟨it_draws_its_family m g, fun S _ => ⟨_, drawsF_exactly m S⟩⟩

theorem what_the_outputs_needF {g : ℕ} (T : Finset (Rd g)) :
    sourceNeeds (kept g) (sufficientF m g) (usesF m g) (T.image (tkF m g)) = ↑(T.image recOf) := by
  ext a
  constructor
  · intro h
    have := h (pr g (drawAll T.toList)) fun t ht => by
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 ht
      refine (drawsF_iff m _ _).2 ?_
      show nmF m _ ∈ drawnBy (drawAll _)
      rw [nmF_tkF, drawn_drawAll, Finset.toList_toFinset]; exact ho
    change a ∈ (↑(keptByFragments (Rec := Rec) keptFrag g (drawAll T.toList)) : Set (ℕ × Bool)) at this
    rwa [kept_is_drawn, drawn_drawAll, Finset.toList_toFinset] at this
  · intro h p hp
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h)
    have := (drawsF_iff m p _).1 (hp _ (Finset.mem_image_of_mem _ ho))
    rw [nmF_tkF] at this
    exact (kept_iff p o).2 this

theorem K1s_tableF (g : ℕ) (B : Finset (Rec g)) (hB : book g ⊆ B) (o o' : Rd g) :
    partyScore (fun _ : ↥B => (eps : ℝ)) (outKeeps (kept g) (sufficientF m g) (usesF m g) (tkF m g) B) o o' = if o = o' then (eps : ℝ) else 0 := by
  have inB : ∀ o : Rd g, recOf o ∈ B := fun o => hB (Finset.mem_image_of_mem _ (Finset.mem_univ o))
  refine K1s_table_of_own_records_is_each_records_cost_on_the_diagonal_and_nought_off_it _ _ (fun o => ⟨recOf o, inB o⟩)
    (fun a b h => recOf_injective (congrArg Subtype.val h)) (fun o a => ?_) o o'
  rw [party_iff]
  simp only [what_the_outputs_needF, Finset.mem_coe]
  constructor
  · rintro ⟨S, h1, h2⟩
    obtain ⟨q, hq, e⟩ := Finset.mem_image.1 h1
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact Subtype.ext e.symm
    · exact absurd (Finset.mem_image.2 ⟨q, hq, e⟩) h2
  · rintro rfl
    exact ⟨∅, by simp, by simp⟩

theorem the_holds_keep_the_tableF (g : ℕ) (B : Finset (Rec g)) (hB : book g ⊆ B) :
    HoldsKeep (partyScore (fun _ : ↥B => (eps : ℝ)) (outKeeps (kept g) (sufficientF m g) (usesF m g) (tkF m g) B)) :=
  ⟨fun _ => such_a_table_is_kept_by_every_rearrangement _ _ (K1s_tableF m eps g B hB) _ _,
    fun _ _ _ => such_a_table_is_kept_by_every_rearrangement _ _ (K1s_tableF m eps g B hB) _ _⟩

include hC in
/-- **2. K1 on held rings made of anything,** every premise of `K1_of_the_forms` proved. -/
theorem K1_on_any_rings [ru : AfterARecord] (heps : 0 < eps) (n : ℕ) (hn : 1 ≤ n) : K1Says m eps C n := by
  have keeps : HoldsKeep (partyScore (fun _ : ↥(keptByFragments (Rec := Rec) keptFrag n (whole n).val.2) => (eps : ℝ))
      (outKeeps (keptByProtocol protocols keptFrag n) (sufficientF m n) (usesF m n) (tkF m n) (keptByFragments keptFrag n (whole n).val.2))) :=
    the_holds_keep_the_tableF m eps n (keptByFragments (Rec := Rec) keptFrag n (whole n).val.2) (by
      rw [kept_is_drawn]
      change _ ⊆ (drawnBy (drawAll _)).image recOf
      rw [drawn_drawAll, Finset.toList_toFinset]
      exact subset_rfl)
  exact APFBuilder.AddedUp.K1_of_the_forms (Raw := fun g => StM m g) (Context := ℕ) (fun g => g) (ringsAt m) (stepAny m) resource (calibration eps) C (DF m) protocols (JF m)
      (actualJointF m) keptFrag (sufficientF m) (usesF m) (fun _ _ => True) (fun _ => (eps : ℝ)) (sentence_5F m) (sentence_6F m) (sentence_7F eps heps) (sentence_8F m)
      ⟨n, occupantF m n⟩ (whole n) (sentences_1_to_4F m eps C hC n hn) (sentence_9F m n)
      (fun r x => ⟨(m.act n (oneKnock r) x.1, x.2), (m.acts _ _ _).trans (one_knock_is_one r _)⟩) (tkF m n) (fun _ => false)
      (fun i x h0 h1 => by
        rw [Bool.xor_false]
        exact (read_against_one_more_ring_the_common_knock_changes_nothing (m.outs n x.1)).2.2 h0 h1 i)
      (fun _ => trivial) (fun t _ => none_left_out m n t) keeps

end Any

end APFSib.OnMarks
