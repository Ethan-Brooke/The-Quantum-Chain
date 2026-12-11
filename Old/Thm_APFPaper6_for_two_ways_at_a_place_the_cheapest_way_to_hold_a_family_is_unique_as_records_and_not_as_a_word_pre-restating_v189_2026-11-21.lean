/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_for_two_ways_at_a_place_the_cheapest_way_to_hold_a_family_is_unique_as_records_and_not_as_a_word
title: B07a and B07b with many admissible configurations, for two ways at a place: on what is kept, which the author ruled a configuration to be, B07b's declared form holds with no guard and B07a's with it; on words the unique minimum fails
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author's word of 2026-11-20 10:42 HST, "Yes", to this seat's question "Is
 a configuration what is kept?" (this seat's record
 RULING_a_configuration_is_what_is_kept_2026-11-20). This seat's
 Thm_APFB07_the_cheapest_way_to_hold_a_family_is_unique_as_records_and_not_as_a_protocol and
 Thm_APFPaper6_in_two_worlds_the_cheapest_way_to_hold_a_family_is_unique_as_records_and_not_as_a_word
 (pass 101), which this file follows; and its files of pass 100 for this world, where the four
 conditions the general theorems need are theorems.
status: PROVED of SUPPLIED data. A consistency statement. RULED: that a configuration is what is
 kept. NOT RULED, and taken from Paper 0's account of where the argmin applies: that the rivals are
 the ways of meeting one task.
consumes_inputs: none as hypotheses.
statement:
 - (every_family_has_an_admissible_protocol_that_keeps_what_it_needs)
 - (at_the_protocol_binding_A2_selects_a_protocol_that_keeps_exactly_what_the_family_needs,
   at_the_protocol_binding_the_unique_minimum_fails) on words.
 - (on_what_is_kept_the_cheapest_way_to_hold_a_family_is_unique,
   on_what_is_kept_A2_selects_what_the_family_needs) on what is kept.
not claimed: that the one-task binding is the source's. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Theorems.Thm_APFB07_the_cheapest_way_to_hold_a_family_is_unique_as_records_and_not_as_a_protocol
import Theorems.Thm_APFPaper6_two_ways_at_a_place_meet_the_eight_declared_forms

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.TwoWays

theorem every_family_has_an_admissible_protocol_that_keeps_what_it_needs (c : Ctx)
    (S : Finset (Dist c)) :
    ∃ p : Pr c, keptP c p = S.biUnion (fam c) ∧
      APFB07a.protocolAdmissible (wholeRes c) (calibration c) (maint c) (suff c) (uses c)
        ((cap c : NNReal) : ℝ) S p := by
  obtain ⟨p, hk, hp⟩ := every_family_has_a_protocol_that_keeps_what_it_needs c S
  exact ⟨p, hk, hp, NNReal.coe_le_coe.mpr (in_budget c p.val)⟩

/-- B07a on words: among all protocols that serve a family, one that keeps exactly what the family
needs is realized and bills least. -/
theorem at_the_protocol_binding_A2_selects_a_protocol_that_keeps_exactly_what_the_family_needs
    (c : Ctx) :
    ∃ realized : Finset (Dist c) → Pr c, (∀ S, keptP c (realized S) = S.biUnion (fam c)) ∧
      APFB07a.A2Selection (Interface := Finset (Dist c)) (Configuration := fun _ => Pr c)
        (fun S p => APFB07a.protocolAdmissible (wholeRes c) (calibration c) (maint c) (suff c)
          (uses c) ((cap c : NNReal) : ℝ) S p)
        (fun _ p => APFB07a.protocolBill (wholeRes c) (calibration c) p) realized :=
  APFB07a.at_the_protocol_binding_a_protocol_that_keeps_exactly_what_the_family_needs_is_selected
    (wholeRes c) (calibration c) (maint c) (suff c) (uses c) (keptP c) (fam c)
    ((cap c : NNReal) : ℝ) (fun S : Finset (Dist c) => S)
    (the_bill_is_the_number_of_records_kept c) (what_is_maintained_is_what_is_kept c)
    (a_sufficient_set_holds_the_record_needed c)
    (every_family_has_an_admissible_protocol_that_keeps_what_it_needs c)

/-- B07b's declared form fails on words: doing nothing and a turn of the first way both keep nothing
and bill nothing. -/
theorem at_the_protocol_binding_the_unique_minimum_fails (c : Ctx) :
    ¬ APFB07b.BWUniqueMinimum (Interface := Finset (Dist c)) (Configuration := fun _ => Pr c)
      (fun S p => APFB07a.protocolAdmissible (wholeRes c) (calibration c) (maint c) (suff c)
        (uses c) ((cap c : NNReal) : ℝ) S p)
      (fun _ p => APFB07a.protocolBill (wholeRes c) (calibration c) p) := by
  have hfin : ∀ k : Fin 3, k ≠ k + 1 := by decide
  have hkt : keptByFragments (Rec := fun _ => Rc) keptFrag c
      (Word.cons (Fr.turn1 c) (Word.nil (c.1 + 1, c.2))) = ∅ := by
    show (∅ : Finset Rc) ∪ ∅ = ∅
    rw [Finset.union_empty]
  have hpt : (⟨(c.1 + 1, c.2), Word.cons (Fr.turn1 c) (Word.nil (c.1 + 1, c.2))⟩ :
      WordFrom Fr c) ∈ protocols c := by
    intro r hr
    have hr' : r ∈ (∅ : Finset Rc) := by
      rw [← hkt]
      exact hr
    exact absurd hr' (Finset.notMem_empty r)
  have hne : pOf c [] ≠
      (⟨⟨(c.1 + 1, c.2), Word.cons (Fr.turn1 c) (Word.nil (c.1 + 1, c.2))⟩, hpt⟩ : Pr c) := by
    intro h
    exact hfin c.1 (congrArg (fun p : Pr c => p.val.1.1) h)
  refine APFB07a.at_the_protocol_binding_two_protocols_that_keep_the_same_break_the_unique_minimum
    (wholeRes c) (calibration c) (maint c) (suff c) (uses c) (keptP c) (fam c)
    ((cap c : NNReal) : ℝ) (fun S : Finset (Dist c) => S)
    (the_bill_is_the_number_of_records_kept c) (what_is_maintained_is_what_is_kept c)
    (a_sufficient_set_holds_the_record_needed c) (∅ : Finset (Dist c)) (pOf c [])
    ⟨⟨(c.1 + 1, c.2), Word.cons (Fr.turn1 c) (Word.nil (c.1 + 1, c.2))⟩, hpt⟩
    ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ hne
  · show (∅ : Finset Rc) = (∅ : Finset (Dist c)).biUnion (fam c)
    rw [Finset.biUnion_empty]
  · intro d hd
    exact absurd hd (Finset.notMem_empty d)
  · exact NNReal.coe_le_coe.mpr (in_budget c _)
  · show keptByFragments (Rec := fun _ => Rc) keptFrag c
      (Word.cons (Fr.turn1 c) (Word.nil (c.1 + 1, c.2))) = (∅ : Finset (Dist c)).biUnion (fam c)
    rw [hkt, Finset.biUnion_empty]
  · intro d hd
    exact absurd hd (Finset.notMem_empty d)
  · exact NNReal.coe_le_coe.mpr (in_budget c _)

/-- B07b's declared form, with no guard, on what is kept: the records a family needs are the one
cheapest set of records an admissible protocol keeps. -/
theorem on_what_is_kept_the_cheapest_way_to_hold_a_family_is_unique (c : Ctx) :
    APFB07b.BWUniqueMinimum (Interface := Finset (Dist c)) (Configuration := fun _ => Finset Rc)
      (fun S K => ∃ p : Pr c, keptP c p = K ∧
        APFB07a.protocolAdmissible (wholeRes c) (calibration c) (maint c) (suff c) (uses c)
          ((cap c : NNReal) : ℝ) S p)
      (fun _ K => ((K.card : ℕ) : ℝ)) :=
  APFB07a.on_what_is_kept_the_minimum_is_unique (wholeRes c) (calibration c) (maint c) (suff c)
    (uses c) (keptP c) (fam c) ((cap c : NNReal) : ℝ) (fun S : Finset (Dist c) => S)
    (what_is_maintained_is_what_is_kept c) (a_sufficient_set_holds_the_record_needed c)
    (every_family_has_an_admissible_protocol_that_keeps_what_it_needs c)

/-- B07a's declared form at the same binding: the records the family needs are selected. -/
theorem on_what_is_kept_A2_selects_what_the_family_needs (c : Ctx) :
    APFB07a.A2Selection (Interface := Finset (Dist c)) (Configuration := fun _ => Finset Rc)
      (fun S K => ∃ p : Pr c, keptP c p = K ∧
        APFB07a.protocolAdmissible (wholeRes c) (calibration c) (maint c) (suff c) (uses c)
          ((cap c : NNReal) : ℝ) S p)
      (fun _ K => ((K.card : ℕ) : ℝ)) (fun S => S.biUnion (fam c)) :=
  APFB07a.on_what_is_kept_what_the_family_needs_is_selected (wholeRes c) (calibration c) (maint c)
    (suff c) (uses c) (keptP c) (fam c) ((cap c : NNReal) : ℝ) (fun S : Finset (Dist c) => S)
    (what_is_maintained_is_what_is_kept c) (a_sufficient_set_holds_the_record_needed c)
    (every_family_has_an_admissible_protocol_that_keeps_what_it_needs c)

end APFPaper6.TwoWays
