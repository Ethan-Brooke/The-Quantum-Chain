/-
name: APFAuditor_a_list_of_protocols_that_meets_B06s_nine_sentences_and_in_which_no_drawer_of_one_output_runs_from_the_seat_so_the_reading_rule_does_not_follow
title: A list of protocols that meets B06's nine sentences, and in which no drawer of one output runs from the seat, so the reading rule does not follow
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 280, Closet auditor/280-718a96cc, 22 December 2026, on MSG builder 614 and 615; research, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 On the rebuilt occupant the words, steps, records and prices are kept, and only the list of protocols is varied: the whole word, and for every
 set of outputs a word that first turns the whole reading round and then draws the set.
 1. seat, nine: the nine sentences of B06 hold with this list. signed: the holds keep the table.
 2. reversedRuns: each of the new words runs from a state with no record kept, at epsilon for each output it draws.
 3. noRule: at one read ring both outputs read marked at the seat, and yet no protocol of the list that draws just the first runs from there.
note: The Auditor: "This is a counterexample to an entailment from these typed assumptions." So the reading named rule in row 4129 is a reading more. Row 4127 does not use it. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_AListOfTheWholeWordAndOfWordsThatTurnTheReadingRoundAndThenDrawASet
import Theorems.Thm_APFBuilder_on_every_occupant_of_B06_in_held_rings_K1s_classes_are_the_original_objects_and_each_score_is_the_bill_of_a_protocol_that_draws_what_two_objects_have_alike

set_option autoImplicit false

namespace APFAuditor.List280

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFSib.K1sTableOfOwnRecords

variable (m : APFBuilder.OccupantRebuilt.Made) (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

open APFBuilder.OccupantRebuilt APFSib.K1Experiments

open APFAuditor.Fixed279

theorem reads {g : ℕ} (p : P g) (t : TkM m eps C hC g) :
    (∃ s : Set (Rec g), s ⊆ K g p ∧ A m eps C hC g p s t ∧ V m eps C hC g p t s) ↔
      nmM m eps C hC t ∈ drawn p.val.2 := drawsM_iff m eps C hC (old p) t

theorem exactRot {g : ℕ} (S : Finset (TkM m eps C hC g)) :
    exactPart m eps C hC (rot (S.image (nmM m eps C hC))) S := by
  have e : drawn (rot (S.image (nmM m eps C hC))).val.2 = S.image (nmM m eps C hC) :=
    testWord_draws _ _
  refine ⟨fun t ht => (reads m eps C hC _ t).2 ?_, fun t _ h => ?_⟩
  · rw [e]; exact Finset.mem_image_of_mem _ ht
  · have mem := (reads m eps C hC _ t).1 h
    rw [e] at mem
    obtain ⟨u,hu,eu⟩ := Finset.mem_image.mp mem
    exact nmM_injective m eps C hC eu ▸ hu

theorem seat (g : ℕ) (hg : 1 ≤ g) :
    Sentences1To4 (stepM m) resource (calibration eps) C (DM m eps C hC) menu (J m eps C hC)
      (actualJointM m eps C hC) ⟨g,occupantM m eps C hC g⟩ (base g) ∧
    Sentence9 (Record := Rec) (stepM m) resource (calibration eps) C (DM m eps C hC) menu keptFrag
      (A m eps C hC) (V m eps C hC) (fun _ _ => True) ⟨g, occupantM m eps C hC g⟩ (base g) := by
  have all : exactPart m eps C hC (base g) (occupantM m eps C hC g).carried :=
    the_rebuilt_occupant_draws_its_family m eps C hC g
  have joint := the_rebuilt_occupant_is_irreducibly_joint m eps C hC g hg
  refine ⟨⟨joint,joint.1,?_,all.1,seatM m g,the_whole_reading_follows m eps C hC g⟩,
    all,fun S _ => ⟨_, exactRot m eps C hC S⟩⟩
  refine le_trans (sInf_le ⟨base g, all.1, rfl⟩) ?_
  apply ENNReal.coe_le_coe.2
  change calibration eps g (resource g (whole g).val) ≤ C g
  rw [the_whole_reading_costs_two_epsilon_a_ring]
  exact hC g

theorem nine (heps : 0 < eps) :
    Sentences1To9 (Record := Rec) (stepM m) resource (calibration eps) C (DM m eps C hC) menu (J m eps C hC)
      (actualJointM m eps C hC) keptFrag (A m eps C hC) (V m eps C hC) (fun _ _ => True)
      (fun _ => (eps : ℝ)) := by
  obtain ⟨_,s5,s6,s7,_⟩ := it_meets_B06 m eps C hC heps 1 le_rfl
  refine ⟨⟨_,_,seat m eps C hC 1 le_rfl⟩, ?_, ?_, s7, fun g => ⟨_, exactRot m eps C hC ∅⟩⟩
  · intro g
    obtain ⟨rho,law⟩ := s5 g
    exact ⟨rho,fun p => law (old p)⟩
  · intro g p r hr
    obtain ⟨T,ne,tst,sv,need⟩ := s6 g (old p) r hr
    exact ⟨T,ne,tst,sv,fun q hq => need (old q) hq⟩

theorem noRule :
    let S : Finset (TkM m eps C hC 1) := {tkM m eps C hC 1 (0,false)}
    S ⊆ (occupantM m eps C hC 1).carried ∧
    (∀ t ∈ S, t.1 (APFB01.physicalClass _ (seatM m 1)) = true) ∧
    (∀ p : P 1, exactPart m eps C hC p S →
      ¬ ∃ y, Executes (stepM m) p.val.2 (seatM m 1) y) := by
  intro S
  have sub : S ⊆ (occupantM m eps C hC 1).carried := fun t _ => (none_is_left_out m eps C hC 1).1 t
  refine ⟨sub,fun t ht => (occupantM m eps C hC 1).active t (sub ht),?_⟩
  rintro ⟨w,hw⟩ draw ⟨y,hy⟩
  rcases hw with rfl | ⟨T,rfl⟩
  · have h := (the_rebuilt_occupant_draws_its_family m eps C hC 1).1 _ ((none_is_left_out m eps C hC 1).1 (tkM m eps C hC 1 (0,true)))
    have eq := tkM_injective m eps C hC 1 (Finset.mem_singleton.mp (draw.2 _ trivial h))
    exact Bool.noConfusion (congrArg Prod.snd eq)
  · have hi := (reads m eps C hC _ _).1 (draw.1 _ (Finset.mem_singleton_self _))
    change nmM m eps C hC (tkM m eps C hC 1 (0,false)) ∈ drawn (testWord _ T) at hi
    rw [nmM_tkM,testWord_draws] at hi
    have h := necessary m [fromSeat (fun _ => false)] T.toList (seatM m 1) y hy (0,false)
      (Finset.mem_toList.mpr hi)
    rw [show readAgainst (m.outs 1 (seatM m 1).1) = fun _ => true from funext (seatM_reads m 1)] at h
    change (fromSeat (fun _ => false : Outs 1)).act (fun _ => true) (0,false) = true at h
    rw [every_reading_is_reached_from_the_seat] at h
    contradiction

theorem needs {g : ℕ} (T : Finset (Rd g)) :
    sourceNeeds (K g) (A m eps C hC g) (V m eps C hC g) (T.image (tkM m eps C hC g)) =
      ↑(T.image recOf) := by
  ext a
  constructor
  · intro h
    have := h (rot T) fun t ht => by
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 ht
      refine (reads m eps C hC _ _).2 ?_
      show nmM m eps C hC _ ∈ drawn (testWord _ T)
      rw [nmM_tkM, testWord_draws]; exact ho
    change a ∈ (↑(keptByFragments (Rec := Rec) keptFrag g (testWord [fromSeat (fun _ => false)] T)) : Set (ℕ × Bool)) at this
    rwa [kept_is_drawn, testWord_draws] at this
  · intro h p hp
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h)
    have := (reads m eps C hC p _).1 (hp _ (Finset.mem_image_of_mem _ ho))
    rw [nmM_tkM] at this
    exact (kept_iff (old p) o).2 this

theorem table (g : ℕ) (B : Finset (Rec g)) (hB : book g ⊆ B) (o o' : Rd g) :
    partyScore (fun _ : ↥B => (eps : ℝ)) (outKeeps (K g) (A m eps C hC g) (V m eps C hC g)
      (tkM m eps C hC g) B) o o' = if o = o' then (eps : ℝ) else 0 := by
  have inB : ∀ o : Rd g, recOf o ∈ B := fun o => hB (Finset.mem_image_of_mem _ (Finset.mem_univ o))
  refine K1s_table_of_own_records_is_each_records_cost_on_the_diagonal_and_nought_off_it _ _ (fun o => ⟨recOf o, inB o⟩)
    (fun a b h => recOf_injective (congrArg Subtype.val h)) (fun o a => ?_) o o'
  rw [party_iff]
  simp only [needs, Finset.mem_coe]
  constructor
  · rintro ⟨S, h1, h2⟩
    obtain ⟨q, hq, e⟩ := Finset.mem_image.1 h1
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact Subtype.ext e.symm
    · exact absurd (Finset.mem_image.2 ⟨q, hq, e⟩) h2
  · rintro rfl
    exact ⟨∅, by simp, by simp⟩

theorem signed (g : ℕ) (B : Finset (Rec g)) (hB : book g ⊆ B) :
    HoldsKeep (partyScore (fun _ : ↥B => (eps : ℝ))
      (outKeeps (K g) (A m eps C hC g) (V m eps C hC g) (tkM m eps C hC g) B)) :=
  ⟨fun _ => such_a_table_is_kept_by_every_rearrangement _ _ (table m eps C hC g B hB) _ _,
    fun _ _ _ => such_a_table_is_kept_by_every_rearrangement _ _ (table m eps C hC g B hB) _ _⟩

include hC in
theorem reversedRuns {g : ℕ} (T : Finset (Rd g)) :
    ∃ x : StM m g, x.2 = ∅ ∧ CtM m eps C g x (rev T) ∧
      calibration eps g (resource g (rev T)) = eps * T.card := by
  obtain ⟨a,_,ha⟩ := every_combination m g (fun _ => false)
  refine ⟨(a,∅),rfl,(exactMenu m eps C hC [fromSeat (fun _ => false)] _ rfl T).mpr ?_,?_⟩
  · intro i _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i,?_⟩
    change (fromSeat (fun _ => false : Outs g)).act (readAgainst (m.outs g a)) i = true
    rw [ha]
    obtain ⟨r,t⟩ := i
    cases t <;> simp [fromSeat,Hold.act,mono]
  · rw [bill]
    simp only [rev, testWord_draws]

end APFAuditor.List280
