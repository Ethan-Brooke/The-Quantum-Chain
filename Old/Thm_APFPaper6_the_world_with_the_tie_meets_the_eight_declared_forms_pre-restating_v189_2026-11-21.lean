/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_the_world_with_the_tie_meets_the_eight_declared_forms
title: The world with the tie meets all eight declared forms on the supplied data, where the capacity allows one record, and B02 with its second sentence; the cost of a family is the number of records it needs, the pair's record counted as one
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. This seat's
 Thm_APFPaper6_the_mark_world_meets_the_eight_declared_forms (pass 86), from its line 88 to its end,
 and Thm_APFPaper6_two_ways_at_a_place_meet_the_eight_declared_forms (this pass): the proofs here
 follow them step for step. This seat's files of pass 99 for this world.
status: PROVED of SUPPLIED data, for every capacity of at least one record and every place of the
 tie. A consistency statement. The making of the mark of the pair is itself supplied and NOT RULED.
 THE BINDINGS OF B07a AND B07b ARE THIN: at each interface the one admissible configuration is the
 occupant's physical object. They are not the source's.
consumes_inputs: none as hypotheses.
statement:
 - (what_a_reading_word_keeps, what_a_reading_protocol_keeps,
   the_bill_is_the_number_of_records_kept, what_is_maintained_is_what_is_kept,
   a_sufficient_set_holds_the_record_needed, what_a_family_needs,
   every_family_has_a_protocol_that_keeps_what_it_needs, family_cost_is_the_number_of_records_needed,
   one_distinction_costs_one_record, a_support_novel_distinction_adds_a_record) the cost of a family
   is the number of records it needs. The capacity is not used here.
 - (the_world_with_the_tie_meets_B06) the present declared form of B06, read off the proposed form
   of pass 97.
 - (a_distinctions_record_is_in_the_protocol_that_reads_it,
   the_world_with_the_tie_meets_the_eight_declared_forms)
 - (every_combination_of_sides_of_the_distinctions_is_held,
   the_world_with_the_tie_meets_B02_with_its_second_sentence)
not claimed: that the bindings are the source's; that there is a making of the mark of the pair;
 that the sides the records allow are the sides that can be found (pass 94 tests that at one place).
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APFPaper6_TiedGridEightForms
import Definitions.Def_APF_B02_DeclaredInput_r2_proposed
import Theorems.Thm_APFPaper6_the_world_with_the_tie_meets_the_reduced_B06_with_the_bill_said_of_processes
import Theorems.Thm_APFB06_the_proposed_form_with_the_bill_said_of_processes_and_what_it_gives
import Theorems.Thm_APFB06_the_proposed_form_of_the_reduced_B06_on_words_and_what_it_gives
import Theorems.Thm_APFB06_the_proposed_form_of_the_reduced_B06_and_what_it_gives
import Theorems.Thm_APFPaper1_familyCost_count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.TiedGrid

/-! ### The cost of a family is the number of records it needs -/

theorem what_a_reading_word_keeps (k c : Ctx) (l : List Dn) :
    keptByFragments (Rec := fun _ => Rc) keptFrag k (rdW c l) =
      l.toFinset.image (recOfDn c) := by
  induction l with
  | nil =>
    show (∅ : Finset Rc) = _
    simp
  | cons d l ih =>
    show kf (rdFr c d) ∪ keptByFragments (Rec := fun _ => Rc) keptFrag k (rdW c l) = _
    rw [what_a_reading_fragment_keeps, ih, List.toFinset_cons, Finset.image_insert,
      Finset.insert_eq]

theorem what_a_reading_protocol_keeps (c : Ctx) (l : List Dn) :
    keptP c (pOfList c l) = l.toFinset.image (recOfDn c) := what_a_reading_word_keeps c c l

theorem the_bill_is_the_number_of_records_kept (c : Ctx) (p : Pr c) :
    ((calibration c (wholeRes c p) : NNReal) : ℝ) = ((keptP c p).card : ℝ) :=
  NNReal.coe_natCast _

theorem what_is_maintained_is_what_is_kept (c : Ctx) (p : Pr c) :
    maint c p = (↑(keptP c p) : Set Rc) := rfl

theorem a_sufficient_set_holds_the_record_needed (c : Ctx) (p : Pr c) (sigma : Set Rc)
    (D : Dist c) (h : suff c p sigma D) : (↑(fam c D) : Set Rc) ⊆ sigma := by
  intro r hr
  have hr' : r = recOfD c D := Finset.mem_singleton.mp (Finset.mem_coe.mp hr)
  rw [hr']
  exact h

/-- What a family needs, said by what its members read. -/
theorem what_a_family_needs (c : Ctx) (S : Finset (Dist c)) :
    S.biUnion (fam c) = (S.image (keyOf c)).image (recOfDn c) := by
  ext r
  constructor
  · intro hr
    obtain ⟨D, hD, hrD⟩ := Finset.mem_biUnion.mp hr
    have e : r = recOfD c D := Finset.mem_singleton.mp hrD
    rw [e]
    exact Finset.mem_image.mpr ⟨keyOf c D, Finset.mem_image.mpr ⟨D, hD, rfl⟩, rfl⟩
  · intro hr
    obtain ⟨d, hd, e⟩ := Finset.mem_image.mp hr
    obtain ⟨D, hD, e'⟩ := Finset.mem_image.mp hd
    rw [← e, ← e']
    exact Finset.mem_biUnion.mpr ⟨D, hD, Finset.mem_singleton_self _⟩

/-- Every family has a protocol that keeps exactly the records the family needs. -/
theorem every_family_has_a_protocol_that_keeps_what_it_needs (c : Ctx) (S : Finset (Dist c)) :
    ∃ p : Pr c, keptP c p = S.biUnion (fam c) ∧ ∀ D ∈ S, ∃ sigma : Set Rc,
      sigma ⊆ maint c p ∧ suff c p sigma D ∧ uses c p D sigma := by
  have hk : keptP c (pOfList c (S.image (keyOf c)).toList) = S.biUnion (fam c) := by
    rw [what_a_reading_protocol_keeps, Finset.toList_toFinset, what_a_family_needs]
  refine ⟨pOfList c (S.image (keyOf c)).toList, hk, fun D hD =>
    ⟨maint c (pOfList c (S.image (keyOf c)).toList), fun _ h => h, ?_, trivial⟩⟩
  show recOfD c D ∈ (↑(keptP c (pOfList c (S.image (keyOf c)).toList)) : Set Rc)
  rw [hk]
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨D, hD, Finset.mem_singleton_self _⟩)

/-- Family cost is the number of records the family needs. -/
theorem family_cost_is_the_number_of_records_needed (c : Ctx) (S : Finset (Dist c)) :
    fcost c S = ((S.biUnion (fam c)).card : ℝ) :=
  APFPaper1.Source.familyCost_eq_card_of_available (wholeRes c) (calibration c) (maint c)
    (suff c) (uses c) (keptP c) (fam c) (the_bill_is_the_number_of_records_kept c)
    (what_is_maintained_is_what_is_kept c) (a_sufficient_set_holds_the_record_needed c) S
    (every_family_has_a_protocol_that_keeps_what_it_needs c S)

theorem one_distinction_costs_one_record (c : Ctx) (D : Dist c) : fcost c {D} = 1 := by
  rw [family_cost_is_the_number_of_records_needed, Finset.singleton_biUnion]
  show ((({recOfD c D} : Finset Rc).card : ℕ) : ℝ) = 1
  rw [Finset.card_singleton]
  norm_num

/-- B05's floor: a support-novel distinction adds a record. -/
theorem a_support_novel_distinction_adds_a_record (c : Ctx) (S : Finset (Dist c)) (D : Dist c)
    (hnov : APFPaper1.Source.supportNovel (wholeRes c) (calibration c) (maint c) (suff c)
      (uses c) S D) :
    (1 : ℝ) ≤ fcost c (insert D S) - fcost c S := by
  have hnot : recOfD c D ∉ S.biUnion (fam c) := by
    intro hmem
    obtain ⟨eta, heta, h⟩ := hnov
    obtain ⟨p, hk, hp⟩ := every_family_has_a_protocol_that_keeps_what_it_needs c S
    refine h p hp ?_ ⟨maint c p, fun _ hr => hr, ?_⟩
    · have hcS : APFPaper1.Source.familyCost (wholeRes c) (calibration c) (maint c) (suff c)
          (uses c) S = ((S.biUnion (fam c)).card : ℝ) :=
        family_cost_is_the_number_of_records_needed c S
      rw [hcS, the_bill_is_the_number_of_records_kept c p, hk]
      linarith
    · show recOfD c D ∈ (↑(keptP c p) : Set Rc)
      rw [hk]
      exact Finset.mem_coe.mpr hmem
  have hc : ((insert D S).biUnion (fam c)).card = (S.biUnion (fam c)).card + 1 := by
    rw [Finset.biUnion_insert]
    show ({recOfD c D} ∪ S.biUnion (fam c)).card = _
    rw [Finset.singleton_union, Finset.card_insert_of_notMem hnot]
  rw [family_cost_is_the_number_of_records_needed, family_cost_is_the_number_of_records_needed, hc]
  push_cast
  linarith

/-! ### B06, and the eight -/

/-- The present declared form of B06, read off the proposed form of pass 97. -/
theorem the_world_with_the_tie_meets_B06 (C : NNReal) (hC : 1 ≤ C) (p0 : V3) :
    APFB06.AmendedB06_20260914 (InClass C)
      (fun c => APFB06.physicalDomain (InClass C c) (Delta c) (each_distinction_respects C hC c))
      protocols
      (fun c => APFB06.extensionalJoint (maint c)
        (fun p s t => suff c p s
          (APFB06.taskEquiv (InClass C c) (Delta c) (each_distinction_respects C hC c) t))
        (fun p t s => uses c p
          (APFB06.taskEquiv (InClass C c) (Delta c) (each_distinction_respects C hC c) t) s))
      wholeRes calibration (cap C) (actualJoint C (each_distinction_respects C hC) p0) :=
  APFB06.the_proposed_form_gives_the_form_of_2026_09_14 _ _ _ _ _ _ _ _ _ _ _ _ _
    (APFB06.the_form_on_words_gives_the_form_for_sentences_1_to_9 _ _ _ _ _ _ _ _ _ _ _ _ _
      (APFB06.the_bill_on_processes_gives_the_form_on_words _ _ _ _ _ _ _ _ _ _ _ _ _
        (the_world_with_the_tie_meets_the_proposed_form_with_the_bill_said_of_processes C hC p0)))

theorem a_distinctions_record_is_in_the_protocol_that_reads_it (c : Ctx) (D : Dist c) :
    recOfD c D ∈ maint c (pRead c (keyOf c D)) := by
  show recOfDn c (keyOf c D) ∈ (↑(kf (rdFr c (keyOf c D)) ∪ (∅ : Finset Rc)) : Set Rc)
  rw [Finset.union_empty, what_a_reading_fragment_keeps]
  exact Finset.mem_coe.mpr (Finset.mem_singleton_self _)

/-- All eight declared forms hold on the supplied data, for every capacity of at least one record
and every place of the tie. -/
theorem the_world_with_the_tie_meets_the_eight_declared_forms (C : NNReal) (hC : 1 ≤ C)
    (p0 : V3) : EightHold C (each_distinction_respects C hC) p0 := by
  have hdesc : ∀ (c : Ctx) (f : APFB01.PhysicalState (InClass C c) → Prop),
      APFB01.Descends (InClass C c) (fun x : St => f (APFB01.physicalClass (InClass C c) x)) :=
    fun c f => ⟨f, fun x => Iff.rfl⟩
  refine ⟨fun c => ⟨hdesc c, hdesc c, hdesc c, hdesc c⟩, ?_, ?_, ?_, ?_,
    the_world_with_the_tie_meets_B06 C hC p0, ?_, ?_⟩
  · rintro c ⟨f, hf⟩
    have hne : f (((fun _ => true), (fun _ _ => TwoWaysGrid.zeroJ)) : St) ≠
        f (((fun _ => false), (fun _ _ => TwoWaysGrid.zeroJ)) : St) := by
      obtain ⟨d, rfl⟩ := hf
      cases d <;> exact fun h => Bool.noConfusion h
    exact ⟨fun x y h => each_distinction_respects C hC c ⟨f, hf⟩ x y h, ⟨_, _, hne⟩,
      pRead c (keyOf c ⟨f, hf⟩), maint c (pRead c (keyOf c ⟨f, hf⟩)), fun _ hr => hr,
      a_distinctions_record_is_in_the_protocol_that_reads_it c ⟨f, hf⟩, trivial⟩
  · intro c D
    show 0 < fcost c {D}
    rw [one_distinction_costs_one_record]
    exact one_pos
  · intro c
    show (0 : ℝ) ≤ ((C : NNReal) : ℝ)
    exact NNReal.coe_nonneg _
  · intro c
    exact ⟨one_pos, fun S D _ _ _ hnov => a_support_novel_distinction_adds_a_record c S D hnov⟩
  · intro i
    exact ⟨rfl, fun G _ => le_refl _⟩
  · intro i
    exact ⟨APFB01.physicalClass (InClass C i) (occ p0), ⟨rfl, fun H _ => le_refl _⟩,
      fun H hH => hH.1⟩

/-! ### B02 with its second sentence -/

/-- Every combination of sides of the distinctions of a context is held by some raw state. -/
theorem every_combination_of_sides_of_the_distinctions_is_held (c : Ctx) :
    APFB02.EveryCombinationHeld (fun (D : {f : St → Bool // Delta c f}) (x : St) => D.val x) := by
  intro S v
  have hex : ∃ g : Rc → Bool, ∀ d : Dn, g (recOfDn c d) = v (dd c d) := by
    classical
    refine ⟨fun r => if h : ∃ d : Dn, recOfDn c d = r then v (dd c (Classical.choose h))
      else false, fun d => ?_⟩
    have h : ∃ d' : Dn, recOfDn c d' = recOfDn c d := ⟨d, rfl⟩
    show (if h : ∃ d' : Dn, recOfDn c d' = recOfDn c d then v (dd c (Classical.choose h))
      else false) = v (dd c d)
    rw [dif_pos h, a_record_tells_what_it_is_of c (Classical.choose_spec h)]
  obtain ⟨g, hg⟩ := hex
  refine ⟨((g, (fun _ _ => TwoWaysGrid.zeroJ)) : St), fun e _ => ?_⟩
  obtain ⟨d, rfl⟩ := every_distinction_is_a_reading c e
  show readSide c d ((g, (fun _ _ => TwoWaysGrid.zeroJ)) : St) = v (dd c d)
  rw [a_reading_is_of_its_record]
  exact hg d

/-- B02 with the sentence added on 2026-11-14 (every combination of sides is held by some potential
state), on this world. -/
theorem the_world_with_the_tie_meets_B02_with_its_second_sentence (C : NNReal) (hC : 1 ≤ C)
    (p0 : V3) :
    APFB02.B02SourceMeaning_r2 (Context := Ctx) (X := fun _ => St)
      (Q := fun g => WordFrom Fr g) (P := fun g => {p : WordFrom Fr g // p ∈ protocols g})
      (Record := fun _ => Rc) (InClass C) Delta maint suff uses :=
  ⟨(the_world_with_the_tie_meets_the_eight_declared_forms C hC p0).2.1,
    fun c => every_combination_of_sides_of_the_distinctions_is_held c⟩

end APFPaper6.TiedGrid
