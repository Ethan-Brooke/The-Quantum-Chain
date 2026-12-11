/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_mark_world_meets_the_eight_declared_forms
title: The place with three marks meets the eight declared forms on the supplied data, B01 in each context, and B02 with its second sentence
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. As listed in Def_APFPaper6_MarkWorldSourceData. The proofs follow, step for
 step, the pull-back seat's Thm_APFB06_two_sided_world_meets_the_forms_and_the_scoped_reading (pass 134,
 not bundled; read, not imported), with one change of substance: there, different raw states have
 different continuation classes, so every distinction is fixed by what can follow for free; here a
 held state has raw states without end, and that the distinctions are fixed by what can follow is
 this seat's what_can_follow_tells_the_records_apart. Thm_APFPaper1_familyCost_count (that seat's, in
 this tree with its bytes unchanged) is imported. FOUNDATION_INPUTS revision 2026-11-18.3, read on the
 build machine on 2026-11-19.
status: PROVED of SUPPLIED data. This is a CONSISTENCY statement: the eight declared forms can all hold
 together with the grid world's two-part number, three marks, makings that keep records and a turn that
 keeps none. It derives nothing from the eight. B07a and B07b hold with one configuration allowed at
 each interface, so with nothing to choose between. A2's formal fidelity is NOT CERTIFIED.
consumes_inputs: none as hypotheses. The eight declared forms are the CONCLUSION, on supplied data.
statement:
 - (each_distinction_respects) each distinction of each context is fixed by what can follow.
 - (a_context_has_its_two_distinctions_and_no_other, the_record_a_distinction_needs,
   what_a_reading_word_keeps, what_a_reading_protocol_keeps, the_bill_is_the_number_of_records_kept,
   what_is_maintained_is_what_is_kept, a_sufficient_set_holds_the_record_needed, what_a_family_needs,
   every_family_has_a_protocol_that_keeps_what_it_needs, family_cost_is_the_number_of_records_needed,
   one_distinction_costs_one_record, a_support_novel_distinction_adds_a_record) the cost of a family is
   the number of records it needs.
 - (the_first_record_is_in_the_keeping_protocol, the_mark_world_meets_B06,
   both_own_records_are_in_the_protocol_that_keeps_both)
 - (the_mark_world_meets_the_eight_declared_forms) EightHold.
 - (every_combination_of_sides_of_the_distinctions_is_held,
   the_mark_world_meets_B02_with_its_second_sentence) B02 with the sentence added on 2026-11-14.
not claimed: anything of the eight for ways between places; the occupant statement; that drawing is
 keeping; that every record is needed for a tested family. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APFPaper6_MarkWorldSourceData
import Definitions.Def_APF_B02_DeclaredInput_r2_proposed
import Theorems.Thm_APFPaper6_what_is_held_at_a_mark_is_the_records_and_the_kind
import Theorems.Thm_APFPaper1_familyCost_count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.MarkWorld

/-! ### The distinctions and what they need -/

/-- Each distinction of each context is fixed by what can follow: raw states of one held state have the
same six records. -/
theorem each_distinction_respects : Respects := by
  intro g d x y h
  have e := what_can_follow_tells_the_records_apart g x y h
  obtain ⟨f, hf⟩ := d
  rcases hf with rfl | rfl
  · show x.1 (g, true) = y.1 (g, true)
    rw [e]
  · show x.1 (g, false) = y.1 (g, false)
    rw [e]

/-- A context has its two distinctions and no other. -/
theorem a_context_has_its_two_distinctions_and_no_other (g : Fin 3) (d : Dist g) :
    d = dd g true ∨ d = dd g false := by
  obtain ⟨f, hf⟩ := d
  rcases hf with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem the_record_a_distinction_needs (g : Fin 3) (s : Bool) : recOf g (dd g s) = (g, s) := by
  cases s <;> rfl

theorem what_a_reading_word_keeps (k g : Fin 3) (l : List Bool) :
    keptByFragments (Rec := fun _ => Rc) keptFrag k (readW g l) =
      l.toFinset.image (fun s => (g, s)) := by
  induction l with
  | nil =>
    show (∅ : Finset Rc) = _
    simp
  | cons s l ih =>
    show ({(g, s)} : Finset Rc) ∪ keptByFragments (Rec := fun _ => Rc) keptFrag k (readW g l) = _
    rw [ih, List.toFinset_cons, Finset.image_insert, Finset.insert_eq]

theorem what_a_reading_protocol_keeps (g : Fin 3) (l : List Bool) :
    keptP g (pOf g l) = l.toFinset.image (fun s => (g, s)) := what_a_reading_word_keeps g g l

theorem the_bill_is_the_number_of_records_kept (g : Fin 3) (p : Pr g) :
    ((calibration g (wholeRes g p) : NNReal) : ℝ) = ((keptP g p).card : ℝ) :=
  NNReal.coe_natCast _

theorem what_is_maintained_is_what_is_kept (g : Fin 3) (p : Pr g) :
    maint g p = (↑(keptP g p) : Set Rc) := rfl

theorem a_sufficient_set_holds_the_record_needed (g : Fin 3) (p : Pr g) (sigma : Set Rc)
    (d : Dist g) (h : suff g p sigma d) : (↑(fam g d) : Set Rc) ⊆ sigma := by
  intro r hr
  have hr' : r = recOf g d := Finset.mem_singleton.mp (Finset.mem_coe.mp hr)
  rw [hr']
  exact h

/-- What a family needs, said by the sides of its members. -/
theorem what_a_family_needs (g : Fin 3) (S : Finset (Dist g)) :
    S.biUnion (fam g) = (S.image (fun d : Dist g => d.val probe)).image (fun s => (g, s)) := by
  ext r
  constructor
  · intro hr
    obtain ⟨d, hd, hrd⟩ := Finset.mem_biUnion.mp hr
    have e : r = recOf g d := Finset.mem_singleton.mp hrd
    rw [e]
    exact Finset.mem_image.mpr ⟨d.val probe, Finset.mem_image.mpr ⟨d, hd, rfl⟩, rfl⟩
  · intro hr
    obtain ⟨s, hs, e⟩ := Finset.mem_image.mp hr
    obtain ⟨d, hd, e'⟩ := Finset.mem_image.mp hs
    rw [← e, ← e']
    exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_singleton_self _⟩

/-- Every family has a protocol that keeps exactly the records the family needs. -/
theorem every_family_has_a_protocol_that_keeps_what_it_needs (g : Fin 3) (S : Finset (Dist g)) :
    ∃ p : Pr g, keptP g p = S.biUnion (fam g) ∧ ∀ d ∈ S, ∃ sigma : Set Rc,
      sigma ⊆ maint g p ∧ suff g p sigma d ∧ uses g p d sigma := by
  have hk : keptP g (pOf g (S.image (fun d : Dist g => d.val probe)).toList) =
      S.biUnion (fam g) := by
    rw [what_a_reading_protocol_keeps, Finset.toList_toFinset, what_a_family_needs]
  refine ⟨pOf g (S.image (fun d : Dist g => d.val probe)).toList, hk, fun d hd =>
    ⟨maint g (pOf g (S.image (fun d : Dist g => d.val probe)).toList), fun _ h => h, ?_, trivial⟩⟩
  show recOf g d ∈
    (↑(keptP g (pOf g (S.image (fun d : Dist g => d.val probe)).toList)) : Set Rc)
  rw [hk]
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_singleton_self _⟩)

/-- Family cost is the number of records the family needs. -/
theorem family_cost_is_the_number_of_records_needed (g : Fin 3) (S : Finset (Dist g)) :
    fcost g S = ((S.biUnion (fam g)).card : ℝ) :=
  APFPaper1.Source.familyCost_eq_card_of_available (wholeRes g) (calibration g) (maint g)
    (suff g) (uses g) (keptP g) (fam g) (the_bill_is_the_number_of_records_kept g)
    (what_is_maintained_is_what_is_kept g) (a_sufficient_set_holds_the_record_needed g) S
    (every_family_has_a_protocol_that_keeps_what_it_needs g S)

theorem one_distinction_costs_one_record (g : Fin 3) (d : Dist g) : fcost g {d} = 1 := by
  rw [family_cost_is_the_number_of_records_needed, Finset.singleton_biUnion]
  show ((({recOf g d} : Finset Rc).card : ℕ) : ℝ) = 1
  rw [Finset.card_singleton]
  norm_num

/-- B05's floor: a support-novel distinction adds a record. -/
theorem a_support_novel_distinction_adds_a_record (g : Fin 3) (S : Finset (Dist g)) (d : Dist g)
    (hnov : APFPaper1.Source.supportNovel (wholeRes g) (calibration g) (maint g) (suff g)
      (uses g) S d) :
    (1 : ℝ) ≤ fcost g (insert d S) - fcost g S := by
  have hnot : recOf g d ∉ S.biUnion (fam g) := by
    intro hmem
    obtain ⟨eta, heta, h⟩ := hnov
    obtain ⟨p, hk, hp⟩ := every_family_has_a_protocol_that_keeps_what_it_needs g S
    refine h p hp ?_ ⟨maint g p, fun _ hr => hr, ?_⟩
    · have hcS : APFPaper1.Source.familyCost (wholeRes g) (calibration g) (maint g) (suff g)
          (uses g) S = ((S.biUnion (fam g)).card : ℝ) :=
        family_cost_is_the_number_of_records_needed g S
      rw [hcS, the_bill_is_the_number_of_records_kept g p, hk]
      linarith
    · show recOf g d ∈ (↑(keptP g p) : Set Rc)
      rw [hk]
      exact Finset.mem_coe.mpr hmem
  have hc : ((insert d S).biUnion (fam g)).card = (S.biUnion (fam g)).card + 1 := by
    rw [Finset.biUnion_insert]
    show ({recOf g d} ∪ S.biUnion (fam g)).card = _
    rw [Finset.singleton_union, Finset.card_insert_of_notMem hnot]
  rw [family_cost_is_the_number_of_records_needed, family_cost_is_the_number_of_records_needed, hc]
  push_cast
  linarith

/-! ### B06 on the physical domain, at the extensional joint class -/

theorem the_first_record_is_in_the_keeping_protocol : recOf 0 (dd 0 true) ∈ maint 0 pKeep := by
  show recOf 0 (dd 0 true) ∈ (↑(keptP 0 (pOf 0 [true])) : Set Rc)
  rw [what_a_reading_protocol_keeps]
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨true, by decide, rfl⟩)

/-- B06 on this world, with the joint class set to the extensional one. -/
theorem the_mark_world_meets_B06 :
    APFB06.AmendedB06_20260914 InClass
      (fun g => APFB06.physicalDomain (InClass g) (Delta g) (each_distinction_respects g)) protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s
          (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g) t))
        (fun p t s => uses g p
          (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g) t) s))
      wholeRes calibration cap (actualJoint each_distinction_respects) := by
  have hserve : pKeep ∈ APFB06.extensionalJoint (maint 0)
      (fun p s t => suff 0 p s
        (APFB06.taskEquiv (InClass 0) (Delta 0) (each_distinction_respects 0) t))
      (fun p t s => uses 0 p
        (APFB06.taskEquiv (InClass 0) (Delta 0) (each_distinction_respects 0) t) s)
      (alignA each_distinction_respects).carried := by
    intro t ht
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ht
    refine ⟨maint 0 pKeep, fun _ hr => hr, ?_, trivial⟩
    show recOf 0 ((APFB06.taskEquiv (InClass 0) (Delta 0) (each_distinction_respects 0))
      ((APFB06.taskEquiv (InClass 0) (Delta 0) (each_distinction_respects 0)).symm d)) ∈
        maint 0 pKeep
    rw [Equiv.apply_symm_apply, Finset.mem_singleton.mp hd]
    exact the_first_record_is_in_the_keeping_protocol
  have hb : calibration 0 (wholeRes 0 pKeep) ≤ cap 0 := in_budget 0 pKeep.val
  refine ⟨⟨0, alignA each_distinction_respects⟩, Set.mem_singleton _, ?_, ?_, pKeep, hserve, occ,
    ⟨⟨occ, occ, ⟨rfl, rfl⟩, rfl⟩, in_budget _ _⟩⟩
  · exact Finset.map_nonempty.mpr ⟨dd 0 true, Finset.mem_singleton_self _⟩
  · refine le_trans (sInf_le ⟨pKeep, hserve, rfl⟩) ?_
    exact ENNReal.coe_le_coe.mpr hb

/-! ### The eight declared forms -/

theorem both_own_records_are_in_the_protocol_that_keeps_both (g : Fin 3) (d : Dist g) :
    recOf g d ∈ maint g (pBoth g) := by
  show recOf g d ∈ (↑(keptP g (pOf g [true, false])) : Set Rc)
  rw [what_a_reading_protocol_keeps]
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d.val probe, ?_, rfl⟩)
  cases d.val probe <;> decide

/-- All eight declared forms hold on the supplied data, B01 in each of the three contexts. -/
theorem the_mark_world_meets_the_eight_declared_forms : EightHold each_distinction_respects := by
  have hdesc : ∀ (g : Fin 3) (f : APFB01.PhysicalState (InClass g) → Prop),
      APFB01.Descends (InClass g) (fun x : St => f (APFB01.physicalClass (InClass g) x)) :=
    fun g f => ⟨f, fun x => Iff.rfl⟩
  refine ⟨fun g => ⟨hdesc g, hdesc g, hdesc g, hdesc g⟩, ?_, ?_, ?_, ?_, the_mark_world_meets_B06,
    ?_, ?_⟩
  · rintro g ⟨d, hd⟩
    have hne : d (((fun _ => true), (⟨0, 0, 0, 0⟩ : Num4)) : St) ≠
        d (((fun _ => false), (⟨0, 0, 0, 0⟩ : Num4)) : St) := by
      rcases hd with rfl | rfl
      · show (true : Bool) ≠ false
        exact fun h => Bool.noConfusion h
      · show (true : Bool) ≠ false
        exact fun h => Bool.noConfusion h
    exact ⟨fun x y h => each_distinction_respects g ⟨d, hd⟩ x y h, ⟨_, _, hne⟩, pBoth g,
      maint g (pBoth g), fun _ hr => hr,
      both_own_records_are_in_the_protocol_that_keeps_both g ⟨d, hd⟩, trivial⟩
  · intro g d
    show 0 < fcost g {d}
    rw [one_distinction_costs_one_record]
    exact one_pos
  · intro g
    show (0 : ℝ) ≤ ((6 : NNReal) : ℝ)
    exact NNReal.coe_nonneg _
  · intro g
    exact ⟨one_pos, fun S d _ _ _ hnov => a_support_novel_distinction_adds_a_record g S d hnov⟩
  · intro i
    exact ⟨rfl, fun G _ => le_refl _⟩
  · intro i
    exact ⟨APFB01.physicalClass (InClass i) occ, ⟨rfl, fun H _ => le_refl _⟩, fun H hH => hH.1⟩

/-! ### B02 with its second sentence -/

/-- Every combination of sides of the distinctions of a context is held by some raw state. -/
theorem every_combination_of_sides_of_the_distinctions_is_held (g : Fin 3) :
    APFB02.EveryCombinationHeld (fun (d : {f : St → Bool // Delta g f}) (x : St) => d.val x) := by
  intro S v
  refine ⟨((fun r => if r.2 then v (dd g true) else v (dd g false)), (⟨0, 0, 0, 0⟩ : Num4)),
    fun e _ => ?_⟩
  rcases a_context_has_its_two_distinctions_and_no_other g e with rfl | rfl
  · rfl
  · rfl

/-- B02 with the sentence added on 2026-11-14 (every combination of sides is held by some potential
state), on this world. -/
theorem the_mark_world_meets_B02_with_its_second_sentence :
    APFB02.B02SourceMeaning_r2 (Context := Fin 3) (X := fun _ => St)
      (Q := fun g => WordFrom Fr g) (P := fun g => {p : WordFrom Fr g // p ∈ protocols g})
      (Record := fun _ => Rc) InClass Delta maint suff uses :=
  ⟨the_mark_world_meets_the_eight_declared_forms.2.1,
    fun g => every_combination_of_sides_of_the_distinctions_is_held g⟩

end APFPaper6.MarkWorld
