/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_two_ways_at_a_place_meet_the_eight_declared_forms
title: Two ways at a place, as a world with records, meet all eight declared forms on the supplied data, and B02 with its second sentence; the cost of a family is the number of records it needs
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. This seat's
 Thm_APFPaper6_the_mark_world_meets_the_eight_declared_forms (pass 86), from its line 88 to its end:
 the proofs here follow it step for step. This seat's files of pass 98 for this world. The general
 theorem familyCost_eq_card_of_available (Thm_APFPaper1_familyCost_count) is used as pass 86 used it;
 its statement was not read again.
status: PROVED of SUPPLIED data. A consistency statement. THE BINDINGS OF B07a AND B07b ARE THIN: at
 each interface the one admissible configuration is the occupant's physical object. They are not the
 source's, and nothing about choosing among configurations is tested by them.
consumes_inputs: none as hypotheses.
statement:
 - (the_key_gives_the_record, the_key_of_a_distinction, the_bill_is_the_number_of_records_kept,
   what_is_maintained_is_what_is_kept, a_sufficient_set_holds_the_record_needed,
   what_a_reading_protocol_keeps, what_a_family_needs,
   every_family_has_a_protocol_that_keeps_what_it_needs, family_cost_is_the_number_of_records_needed,
   one_distinction_costs_one_record, a_support_novel_distinction_adds_a_record) the cost of a family
   is the number of records it needs.
 - (two_ways_at_a_place_meet_B06) the present declared form of B06, read off the proposed form of
   pass 97 through passes 96 and 95.
 - (a_distinctions_record_is_in_the_protocol_that_reads_it,
   two_ways_at_a_place_meet_the_eight_declared_forms)
 - (every_combination_of_sides_of_the_distinctions_is_held,
   two_ways_at_a_place_meet_B02_with_its_second_sentence)
not claimed: that the bindings are the source's; anything about the tie, which this world does not
 have. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APFPaper6_TwoWaysEightForms
import Definitions.Def_APF_B02_DeclaredInput_r2_proposed
import Theorems.Thm_APFPaper6_two_ways_at_a_place_meet_the_reduced_B06_with_the_bill_said_of_processes
import Theorems.Thm_APFB06_the_proposed_form_with_the_bill_said_of_processes_and_what_it_gives
import Theorems.Thm_APFB06_the_proposed_form_of_the_reduced_B06_on_words_and_what_it_gives
import Theorems.Thm_APFB06_the_proposed_form_of_the_reduced_B06_and_what_it_gives
import Theorems.Thm_APFPaper1_familyCost_count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.TwoWays

/-! ### The cost of a family is the number of records it needs -/

theorem the_key_gives_the_record (c : Ctx) (D : Dist c) :
    recOfD c D = recOf (keyOf c D).1 c (keyOf c D).2 := rfl

theorem the_key_of_a_distinction (c : Ctx) (d : Bool × Bool) : keyOf c (dd c d) = d := rfl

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

theorem what_a_reading_protocol_keeps (c : Ctx) (l : List (Bool × Bool)) :
    keptP c (pOf c l) = l.toFinset.image (fun d => recOf d.1 c d.2) :=
  what_a_reading_word_keeps c c l

/-- What a family needs, said by the ways and sides of its members. -/
theorem what_a_family_needs (c : Ctx) (S : Finset (Dist c)) :
    S.biUnion (fam c) = (S.image (keyOf c)).image (fun d => recOf d.1 c d.2) := by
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
  have hk : keptP c (pOf c (S.image (keyOf c)).toList) = S.biUnion (fam c) := by
    rw [what_a_reading_protocol_keeps, Finset.toList_toFinset, what_a_family_needs]
  refine ⟨pOf c (S.image (keyOf c)).toList, hk, fun D hD =>
    ⟨maint c (pOf c (S.image (keyOf c)).toList), fun _ h => h, ?_, trivial⟩⟩
  show recOfD c D ∈ (↑(keptP c (pOf c (S.image (keyOf c)).toList)) : Set Rc)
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
theorem two_ways_at_a_place_meet_B06 :
    APFB06.AmendedB06_20260914 InClass
      (fun c => APFB06.physicalDomain (InClass c) (Delta c) (each_distinction_respects c)) protocols
      (fun c => APFB06.extensionalJoint (maint c)
        (fun p s t => suff c p s
          (APFB06.taskEquiv (InClass c) (Delta c) (each_distinction_respects c) t))
        (fun p t s => uses c p
          (APFB06.taskEquiv (InClass c) (Delta c) (each_distinction_respects c) t) s))
      wholeRes calibration cap (actualJoint each_distinction_respects) :=
  APFB06.the_proposed_form_gives_the_form_of_2026_09_14 _ _ _ _ _ _ _ _ _ _ _ _ _
    (APFB06.the_form_on_words_gives_the_form_for_sentences_1_to_9 _ _ _ _ _ _ _ _ _ _ _ _ _
      (APFB06.the_bill_on_processes_gives_the_form_on_words _ _ _ _ _ _ _ _ _ _ _ _ _
        two_ways_at_a_place_meet_the_proposed_form_with_the_bill_said_of_processes))

theorem a_distinctions_record_is_in_the_protocol_that_reads_it (c : Ctx) (D : Dist c) :
    recOfD c D ∈ maint c (pOf c [keyOf c D]) := by
  show recOfD c D ∈ (↑(keptP c (pOf c [keyOf c D])) : Set Rc)
  rw [what_a_reading_protocol_keeps]
  exact Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨keyOf c D, List.mem_toFinset.mpr (List.mem_singleton.mpr rfl), rfl⟩)

/-- All eight declared forms hold on the supplied data, B01 in each of the nine contexts. -/
theorem two_ways_at_a_place_meet_the_eight_declared_forms :
    EightHold each_distinction_respects := by
  have hdesc : ∀ (c : Ctx) (f : APFB01.PhysicalState (InClass c) → Prop),
      APFB01.Descends (InClass c) (fun x : St => f (APFB01.physicalClass (InClass c) x)) :=
    fun c f => ⟨f, fun x => Iff.rfl⟩
  refine ⟨fun c => ⟨hdesc c, hdesc c, hdesc c, hdesc c⟩, ?_, ?_, ?_, ?_,
    two_ways_at_a_place_meet_B06, ?_, ?_⟩
  · rintro c ⟨f, hf⟩
    have hne : f (((fun _ => true), ((⟨0, 0, 0, 0⟩ : Num4), (⟨0, 0, 0, 0⟩ : Num4))) : St) ≠
        f (((fun _ => false), ((⟨0, 0, 0, 0⟩ : Num4), (⟨0, 0, 0, 0⟩ : Num4))) : St) := by
      obtain ⟨d, rfl⟩ := hf
      show (true : Bool) ≠ false
      exact fun h => Bool.noConfusion h
    exact ⟨fun x y h => each_distinction_respects c ⟨f, hf⟩ x y h, ⟨_, _, hne⟩,
      pOf c [keyOf c ⟨f, hf⟩], maint c (pOf c [keyOf c ⟨f, hf⟩]), fun _ hr => hr,
      a_distinctions_record_is_in_the_protocol_that_reads_it c ⟨f, hf⟩, trivial⟩
  · intro c D
    show 0 < fcost c {D}
    rw [one_distinction_costs_one_record]
    exact one_pos
  · intro c
    show (0 : ℝ) ≤ ((12 : NNReal) : ℝ)
    exact NNReal.coe_nonneg _
  · intro c
    exact ⟨one_pos, fun S D _ _ _ hnov => a_support_novel_distinction_adds_a_record c S D hnov⟩
  · intro i
    exact ⟨rfl, fun G _ => le_refl _⟩
  · intro i
    exact ⟨APFB01.physicalClass (InClass i) occ, ⟨rfl, fun H _ => le_refl _⟩, fun H hH => hH.1⟩

/-! ### B02 with its second sentence -/

/-- Every combination of sides of the distinctions of a context is held by some raw state. -/
theorem every_combination_of_sides_of_the_distinctions_is_held (c : Ctx) :
    APFB02.EveryCombinationHeld (fun (D : {f : St → Bool // Delta c f}) (x : St) => D.val x) := by
  intro S v
  refine ⟨((fun r => v (dd c (r.1, r.2.2))), ((⟨0, 0, 0, 0⟩ : Num4), (⟨0, 0, 0, 0⟩ : Num4))),
    fun e _ => ?_⟩
  obtain ⟨d, rfl⟩ := every_distinction_is_of_a_way_and_a_side c e
  rfl

/-- B02 with the sentence added on 2026-11-14 (every combination of sides is held by some potential
state), on this world. -/
theorem two_ways_at_a_place_meet_B02_with_its_second_sentence :
    APFB02.B02SourceMeaning_r2 (Context := Ctx) (X := fun _ => St)
      (Q := fun g => WordFrom Fr g) (P := fun g => {p : WordFrom Fr g // p ∈ protocols g})
      (Record := fun _ => Rc) InClass Delta maint suff uses :=
  ⟨two_ways_at_a_place_meet_the_eight_declared_forms.2.1,
    fun c => every_combination_of_sides_of_the_distinctions_is_held c⟩

end APFPaper6.TwoWays
