/-
name: APFBuilder_the_rebuilt_occupant_meets_B06s_nine_sentences_holds_every_distinction_of_its_context_and_has_K1s_typed_form_on_its_own_records_at_a_whole_bill_of_two_n_k_epsilon
title: The rebuilt occupant meets B06's nine sentences, holds every distinction of its context, and has K1's typed form on its own records at a whole bill of two n k epsilon
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, session EthanBrooke-01WrrBvu, 21 December 2026 (MSG builder 610), on the author's "yes" of 22:27 (record 250) and
 Sib 656 to 658; research, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Whatever the rings are made of, each context is held rings, its list is its outputs read against ring 0 and nothing else, and it
    is finite.
 2. The occupant holds every distinction on that list, with none left out (record 250), and is irreducibly joint as ruled. In any
    context of two rings or more, B06's nine sentences hold at once.
 3. The list is one for one with the 2 n outputs. The occupant's protocol keeps exactly 2 n k records, and its whole bill is
    2 n k epsilon, inside the capacity. At the same k, K1's typed form holds on those records.
 4. With the same records kept, two states are the same object exactly when their rings read alike against ring 0. A hold keeps
    different objects different.
note: It shows a context and an occupant for which all this holds together. It does not show that every occupant of B06 has such a context. That there is a context for every number of rings is a feature of the family built here. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_TheRebuiltOccupantItsListItsTasksItsRecordsItsSeatAndWhatItCarries
import Theorems.Thm_APFBuilder_whatever_the_held_rings_are_made_of_what_can_follow_is_read_off_their_outputs_and_the_records_kept_and_the_common_knock_leaves_the_object_as_it_is
import Definitions.Def_APFBuilder_HeldRingsMadeOfAnythingTheirStatesWhenAFragmentRunsAndWhatCanFollow

set_option autoImplicit false

namespace APFBuilder.OccupantRebuilt

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFSib.K1sTableOfOwnRecords

variable (m : Made) (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

theorem tkM_reads (g : ℕ) (o : Rd g) (x : StM m g) :
    (tkM m eps C hC g o).1 (APFB01.physicalClass (CtM m eps C g) x) = readAgainst (m.outs g x.1) o := rfl

theorem tkM_injective (g : ℕ) : Function.Injective (tkM m eps C hC g) := by
  intro o o' h
  by_contra hne
  obtain ⟨x, _, hx⟩ := every_combination m g (fun p => decide (p = o))
  have := congrArg (fun t : TkM m eps C hC g => t.1 (APFB01.physicalClass (CtM m eps C g) (x, ∅))) h
  simp only [tkM_reads, hx] at this
  simp [Ne.symm hne] at this

theorem tkM_nmM {g : ℕ} (t : TkM m eps C hC g) : tkM m eps C hC g (nmM m eps C hC t) = t :=
  Subtype.ext (Classical.choose_spec t.2)

theorem nmM_tkM {g : ℕ} (o : Rd g) : nmM m eps C hC (tkM m eps C hC g o) = o :=
  tkM_injective m eps C hC g (tkM_nmM m eps C hC _)

theorem nmM_injective {g : ℕ} : Function.Injective (nmM m eps C hC (g := g)) := fun t t' h => by
  rw [← tkM_nmM m eps C hC t, ← tkM_nmM m eps C hC t', h]

theorem drawsM_iff {g : ℕ} (p : Pr g) (t : TkM m eps C hC g) :
    (∃ s : Set (Rec g), s ⊆ kept g p ∧ sufficientM m eps C hC g p s t ∧ usesM m eps C hC g p t s) ↔
      nmM m eps C hC t ∈ drawn p.val.2 := by
  rw [← kept_iff]
  constructor
  · rintro ⟨s, h, h', _⟩; exact h h'
  · intro h; exact ⟨{recOf (nmM m eps C hC t)}, by simpa using h, rfl, rfl⟩

theorem seatM_reads (g : ℕ) (o : Rd g) : readAgainst (m.outs g (seatM m g).1) o = true :=
  congrFun (Classical.choose_spec (every_combination m g fun _ => true)).2 o

/-- **7. Each context is held rings,** and no record tells the common knock. -/
theorem each_context_is_held_rings (g : ℕ) :
    IsHeldRings (CtM m eps C g) (DM m eps C hC g) (fun x : StM m g => m.outs g x.1) where
  told x y h t ht := by
    obtain ⟨o, rfl⟩ := ht
    show readAgainst (m.outs g x.1) o = readAgainst (m.outs g y.1) o
    have h : m.outs g x.1 = m.outs g y.1 := h
    rw [h]
  common x := ⟨(m.act g (commonHold (g + 1)) x.1, x.2), (m.acts _ _ _).trans (the_common_hold_is_the_common_knock _ _),
    the_common_knock_leaves_the_object m eps C g x⟩

/-- **8. The occupant holds every distinction its context can make, none left out** (record 250), and its context's list
is finite. -/
theorem none_is_left_out (g : ℕ) :
    (∀ t : TkM m eps C hC g, t ∈ (occupantM m eps C hC g).carried) ∧
      (Set.univ : Set (TkM m eps C hC g)).Finite ∧ (occupantM m eps C hC g).carried.card = 2 * g := by
  have all : ∀ t : TkM m eps C hC g, t ∈ (occupantM m eps C hC g).carried := fun t =>
    Finset.mem_image.2 ⟨nmM m eps C hC t, Finset.mem_univ _, tkM_nmM m eps C hC t⟩
  refine ⟨all, (Finset.finite_toSet _).subset fun t _ => Finset.mem_coe.2 (all t), ?_⟩
  show (Finset.univ.image (tkM m eps C hC g)).card = _
  rw [Finset.card_image_of_injective _ (tkM_injective m eps C hC g), Finset.card_univ]
  simp [mul_comm]

theorem drawsM_exactly {g : ℕ} (S : Finset (TkM m eps C hC g)) :
    DrawsExactly (kept g) (sufficientM m eps C hC g) (usesM m eps C hC g) (fun _ => True)
      (pr g (drawAll (S.image (nmM m eps C hC)).toList)) S := by
  have e : drawn (drawAll (S.image (nmM m eps C hC)).toList) = S.image (nmM m eps C hC) := by
    rw [drawn_drawAll, Finset.toList_toFinset]
  refine ⟨fun t ht => (drawsM_iff m eps C hC _ t).2 ?_, fun t _ h => ?_⟩
  · show nmM m eps C hC t ∈ drawn (drawAll _)
    rw [e]; exact Finset.mem_image_of_mem _ ht
  · have := (drawsM_iff m eps C hC _ t).1 h
    change nmM m eps C hC t ∈ drawn (drawAll _) at this
    rw [e] at this
    obtain ⟨u, hu, eu⟩ := Finset.mem_image.1 this
    exact nmM_injective m eps C hC eu ▸ hu

theorem the_rebuilt_occupant_draws_its_family (g : ℕ) :
    DrawsExactly (kept g) (sufficientM m eps C hC g) (usesM m eps C hC g) (fun _ => True) (whole g)
      (occupantM m eps C hC g).carried := by
  refine ⟨fun t _ => (drawsM_iff m eps C hC _ t).2 ?_, fun t _ _ => (none_is_left_out m eps C hC g).1 t⟩
  show nmM m eps C hC t ∈ drawn (drawAll _)
  rw [drawn_drawAll, Finset.toList_toFinset]; exact Finset.mem_univ _

include hC in
theorem the_whole_reading_follows (g : ℕ) : CtM m eps C g (seatM m g) (whole g).val := by
  rw [what_can_follow_is_read_off_the_outputs]
  obtain ⟨y, hy, _⟩ := drawAll_runs (Finset.univ : Finset (Rd g)).toList (seen m (seatM m g))
    (fun o _ => seatM_reads m g o)
  exact ⟨⟨y, hy⟩, by rw [the_whole_reading_costs_two_epsilon_a_ring]; exact hC g⟩

theorem the_rebuilt_occupant_is_irreducibly_joint (g : ℕ) (hg : 1 ≤ g) :
    (⟨g, occupantM m eps C hC g⟩ : Sigma fun g => OriginalAlignment (CtM m eps C g) (DM m eps C hC g)) ∈
      actualJointM m eps C hC := by
  refine ⟨⟨tkM m eps C hC g (⟨0, hg⟩, false), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, fun t ht => ?_⟩
  obtain ⟨o, _, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨x, _, hx⟩ := every_combination m g fun _ => true
  obtain ⟨y, _, hy⟩ := every_combination m g fun _ => false
  exact whatever_is_drawn_is_irreducibly_joint (each_context_is_held_rings m eps C hC g) (occupantM m eps C hC g) _ ht
    ⟨(x, ∅), (y, ∅), by simp [tkM_reads, hx, hy]⟩

theorem sentences_1_to_4M (g : ℕ) (hg : 1 ≤ g) :
    Sentences1To4 (stepM m) resource (calibration eps) C (DM m eps C hC) protocols (JM m eps C hC)
      (actualJointM m eps C hC) ⟨g, occupantM m eps C hC g⟩ (whole g) := by
  have hJ : whole g ∈ JM m eps C hC g (occupantM m eps C hC g).carried :=
    (the_rebuilt_occupant_draws_its_family m eps C hC g).1
  refine ⟨the_rebuilt_occupant_is_irreducibly_joint m eps C hC g hg,
    (the_rebuilt_occupant_is_irreducibly_joint m eps C hC g hg).1, ?_, hJ, seatM m g,
    the_whole_reading_follows m eps C hC g⟩
  refine le_trans (sInf_le ⟨whole g, hJ, rfl⟩) ?_
  exact ENNReal.coe_le_coe.2 (by rw [the_whole_reading_costs_two_epsilon_a_ring]; exact hC g)

theorem sentence_9M (g : ℕ) :
    Sentence9 (Record := Rec) (stepM m) resource (calibration eps) C (DM m eps C hC) protocols keptFrag
      (sufficientM m eps C hC) (usesM m eps C hC) (fun _ _ => True) ⟨g, occupantM m eps C hC g⟩ (whole g) :=
  ⟨the_rebuilt_occupant_draws_its_family m eps C hC g, fun S _ => ⟨_, drawsM_exactly m eps C hC S⟩⟩

/-- **9. It meets B06's nine sentences,** with the occupant in any context of two rings or more, whatever the rings are
made of. -/
theorem it_meets_B06 (heps : 0 < eps) (g : ℕ) (hg : 1 ≤ g) :
    Sentences1To9 (Record := Rec) (stepM m) resource (calibration eps) C (DM m eps C hC) protocols (JM m eps C hC)
      (actualJointM m eps C hC) keptFrag (sufficientM m eps C hC) (usesM m eps C hC) (fun _ _ => True)
      (fun _ => (eps : ℝ)) := by
  refine ⟨⟨⟨g, occupantM m eps C hC g⟩, whole g, sentences_1_to_4M m eps C hC g hg, sentence_9M m eps C hC g⟩,
    ?_, ?_, ?_, ?_⟩
  · intro g
    refine ⟨fun t => {recOf (nmM m eps C hC t)}, fun p t => (drawsM_iff m eps C hC p t).trans ?_⟩
    rw [Set.singleton_subset_iff]; exact (kept_iff p _).symm
  · intro g p r hr
    have hr' : r ∈ (↑(keptByFragments (Rec := Rec) keptFrag g p.val.2) : Set (ℕ × Bool)) := hr
    rw [kept_is_drawn, Finset.mem_coe, Finset.mem_image] at hr'
    obtain ⟨o, ho, rfl⟩ := hr'
    have nt := nmM_tkM m eps C hC o
    refine ⟨{tkM m eps C hC g o}, Finset.singleton_nonempty _, fun _ _ => trivial, fun t ht => ?_, fun q hq => ?_⟩
    · rw [Finset.mem_singleton.1 ht]; exact (drawsM_iff m eps C hC p _).2 (by rw [nt]; exact ho)
    · have := (drawsM_iff m eps C hC q _).1 (hq _ (Finset.mem_singleton_self _))
      rw [nt] at this
      exact (kept_iff q o).2 this
  · intro g
    refine ⟨by exact_mod_cast heps, fun w => ?_⟩
    rw [bill, kept_is_drawn, Finset.card_image_of_injective _ recOf_injective]
    push_cast; rfl
  · intro g
    exact ⟨_, drawsM_exactly m eps C hC (∅ : Finset (TkM m eps C hC g))⟩

theorem what_the_outputs_needM {g : ℕ} (T : Finset (Rd g)) :
    sourceNeeds (kept g) (sufficientM m eps C hC g) (usesM m eps C hC g) (T.image (tkM m eps C hC g)) =
      ↑(T.image recOf) := by
  ext a
  constructor
  · intro h
    have := h (pr g (drawAll T.toList)) fun t ht => by
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 ht
      refine (drawsM_iff m eps C hC _ _).2 ?_
      show nmM m eps C hC _ ∈ drawn (drawAll _)
      rw [nmM_tkM, drawn_drawAll, Finset.toList_toFinset]; exact ho
    change a ∈ (↑(keptByFragments (Rec := Rec) keptFrag g (drawAll T.toList)) : Set (ℕ × Bool)) at this
    rwa [kept_is_drawn, drawn_drawAll, Finset.toList_toFinset] at this
  · intro h p hp
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h)
    have := (drawsM_iff m eps C hC p _).1 (hp _ (Finset.mem_image_of_mem _ ho))
    rw [nmM_tkM] at this
    exact (kept_iff p o).2 this

theorem K1s_tableM (g : ℕ) (B : Finset (Rec g)) (hB : book g ⊆ B) (o o' : Rd g) :
    partyScore (fun _ : ↥B => (eps : ℝ)) (outKeeps (kept g) (sufficientM m eps C hC g) (usesM m eps C hC g)
      (tkM m eps C hC g) B) o o' = if o = o' then (eps : ℝ) else 0 := by
  have inB : ∀ o : Rd g, recOf o ∈ B := fun o => hB (Finset.mem_image_of_mem _ (Finset.mem_univ o))
  refine K1s_table_of_own_records_is_each_records_cost_on_the_diagonal_and_nought_off_it _ _ (fun o => ⟨recOf o, inB o⟩)
    (fun a b h => recOf_injective (congrArg Subtype.val h)) (fun o a => ?_) o o'
  rw [party_iff]
  simp only [what_the_outputs_needM, Finset.mem_coe]
  constructor
  · rintro ⟨S, h1, h2⟩
    obtain ⟨q, hq, e⟩ := Finset.mem_image.1 h1
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact Subtype.ext e.symm
    · exact absurd (Finset.mem_image.2 ⟨q, hq, e⟩) h2
  · rintro rfl
    exact ⟨∅, by simp, by simp⟩

theorem the_holds_keep_the_table (g : ℕ) (B : Finset (Rec g)) (hB : book g ⊆ B) :
    HoldsKeep (partyScore (fun _ : ↥B => (eps : ℝ))
      (outKeeps (kept g) (sufficientM m eps C hC g) (usesM m eps C hC g) (tkM m eps C hC g) B)) :=
  ⟨fun _ => such_a_table_is_kept_by_every_rearrangement _ _ (K1s_tableM m eps C hC g B hB) _ _,
    fun _ _ _ => such_a_table_is_kept_by_every_rearrangement _ _ (K1s_tableM m eps C hC g B hB) _ _⟩

/-- **10. K1's typed form on the occupant's own records, with the exact bill** (Auditor 273). The list is one for one
with the `2 n` outputs read against ring 0; the whole protocol keeps `2 n k` records, costs `2 n k epsilon` and nothing
else, and that is inside the capacity; and at the same `k` the form on its records meets what K1 asks of a score. -/
theorem K1s_form_and_the_exact_bill (heps : 0 < eps) (n : ℕ) (hn : 1 ≤ n) :
    Function.Bijective (tkM m eps C hC n) ∧
      ∃ k : ℕ, 1 ≤ k ∧
        (keptByFragments (Rec := Rec) keptFrag n (whole n).val.2).card = 2 * n * k ∧
        (calibration eps n (resource n (whole n).val) : ℝ) = (eps : ℝ) * ((2 * n * k : ℕ) : ℝ) ∧
        (calibration eps n (resource n (whole n).val) : ℝ) ≤ C n ∧
        let K := keptByFragments (Rec := Rec) keptFrag n (whole n).val.2
        MeetsK1 (recordForm (fun _ : ↥K => (eps : ℝ)) (partyMark (outKeeps (kept n) (sufficientM m eps C hC n)
          (usesM m eps C hC n) (tkM m eps C hC n) K))) ((eps : ℝ) * k) := by
  obtain ⟨_, h5, h6, h7, h8⟩ := it_meets_B06 m eps C hC heps n hn
  have comb : APFB02.EveryCombinationHeld (fun (d : TkM m eps C hC n) x => d.1 x) := by
    intro S v
    obtain ⟨x, _, hx⟩ := every_combination m n fun o => v (tkM m eps C hC n o)
    refine ⟨APFB01.physicalClass (CtM m eps C n) (x, ∅), fun d _ => ?_⟩
    have e := tkM_reads m eps C hC n (nmM m eps C hC d) (x, ∅)
    rw [tkM_nmM] at e
    exact e.trans ((congrFun hx _).trans (by rw [tkM_nmM]))
  obtain ⟨bij, _, _, _, k, hk, a, b, c, d⟩ := APFAuditor.List273.exactOnOriginal (stepM m) resource (calibration eps) C
    (DM m eps C hC) protocols (JM m eps C hC) (actualJointM m eps C hC) keptFrag (sufficientM m eps C hC)
    (usesM m eps C hC) (fun _ _ => True) (fun _ => (eps : ℝ)) h5 h6 h7 h8 ⟨n, occupantM m eps C hC n⟩ (whole n)
    (sentences_1_to_4M m eps C hC n hn) (sentence_9M m eps C hC n) n (fun x => m.outs n x.1)
    (each_context_is_held_rings m eps C hC n) (tkM m eps C hC n) (fun _ => false)
    (fun i x h0 h1 => by
      rw [Bool.xor_false]
      exact (read_against_one_more_ring_the_common_knock_changes_nothing (m.outs n x.1)).2.2 h0 h1 i)
    (fun _ => trivial) (fun t _ => (none_is_left_out m eps C hC n).1 t) comb (book n)
    (fun T => by
      show sourceNeeds (kept n) (sufficientM m eps C hC n) (usesM m eps C hC n) (T.image (tkM m eps C hC n)) ⊆ _
      rw [what_the_outputs_needM]
      exact Finset.coe_subset.2 (Finset.image_subset_image (Finset.subset_univ T)))
    (the_holds_keep_the_table m eps C hC n (book n) subset_rfl)
  exact ⟨bij, k, hk, a, b, c, d⟩

theorem after_common_knocks (g : ℕ) (K : Finset (Rd g)) : ∀ (n : ℕ) (x : m.X g), ∃ y : m.X g,
    m.outs g y = cknock^[n] (m.outs g x) ∧
      APFB01.physicalClass (CtM m eps C g) (y, K) = APFB01.physicalClass (CtM m eps C g) (x, K)
  | 0, x => ⟨x, rfl, rfl⟩
  | n + 1, x => by
      obtain ⟨y, h1, h2⟩ := after_common_knocks g K n x
      refine ⟨m.act g (commonHold (g + 1)) y, ?_, (the_common_knock_leaves_the_object m eps C g (y, K)).trans h2⟩
      rw [m.acts, the_common_hold_is_the_common_knock, h1, Function.iterate_succ_apply']

include hC in
/-- **11. With the same records kept, two states are the same object exactly when their rings read alike against
ring 0.** -/
theorem same_object_iff_read_alike (g : ℕ) (K : Finset (Rd g)) (x y : m.X g) :
    APFB01.physicalClass (CtM m eps C g) (x, K) = APFB01.physicalClass (CtM m eps C g) (y, K) ↔
      readAgainst (m.outs g x) = readAgainst (m.outs g y) := by
  constructor
  · intro h
    funext o
    exact congrArg (rdM m eps C hC g o) h
  · intro e
    obtain ⟨n, a0, a1⟩ := some_common_knocks_bring_a_ring_to_its_first_state (m.outs g x)
    obtain ⟨n', b0, b1⟩ := some_common_knocks_bring_a_ring_to_its_first_state (m.outs g y)
    obtain ⟨u, hu, cu⟩ := after_common_knocks m eps C g K n x
    obtain ⟨v, hv, cv⟩ := after_common_knocks m eps C g K n' y
    rw [← cu, ← cv]
    refine the_outputs_and_the_records_are_all_there_is m eps C g _ _ (Prod.ext ?_ rfl)
    show m.outs g u = m.outs g v
    rw [hu, hv]
    funext p
    obtain ⟨r, b⟩ := p
    refine Fin.cases ?_ (fun r => ?_) r
    · cases b
      · rw [a0, b0]
      · rw [a1, b1]
    · have p1 := (read_against_one_more_ring_the_common_knock_changes_nothing (cknock^[n] (m.outs g x))).2.2 a0 a1 (r, b)
      have p2 := (read_against_one_more_ring_the_common_knock_changes_nothing (cknock^[n'] (m.outs g y))).2.2 b0 b1 (r, b)
      rw [reading_after_any_common_knocks] at p1 p2
      rw [← p1, ← p2, e]

include hC in
/-- **12. A free step loses nothing.** Two states that are different objects are still different objects after any hold. -/
theorem a_hold_keeps_different_objects_different (g : ℕ) (K : Finset (Rd g)) (h : Hold (g + 1)) (x y : m.X g) :
    APFB01.physicalClass (CtM m eps C g) (m.act g h x, K) = APFB01.physicalClass (CtM m eps C g) (m.act g h y, K) ↔
      APFB01.physicalClass (CtM m eps C g) (x, K) = APFB01.physicalClass (CtM m eps C g) (y, K) := by
  rw [same_object_iff_read_alike m eps C hC, same_object_iff_read_alike m eps C hC, m.acts, m.acts]
  exact which_ring_is_read_against_is_a_name h _ _

end APFBuilder.OccupantRebuilt
