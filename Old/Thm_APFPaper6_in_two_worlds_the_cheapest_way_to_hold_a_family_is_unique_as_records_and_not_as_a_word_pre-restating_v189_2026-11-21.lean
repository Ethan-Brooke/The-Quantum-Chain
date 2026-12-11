/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_in_two_worlds_the_cheapest_way_to_hold_a_family_is_unique_as_records_and_not_as_a_word
title: B07a and B07b with many admissible configurations, in the one-place world and in the world with the tie: at the protocol binding A2 selects a word that keeps exactly what the family needs and the unique minimum fails; said of what is kept, the minimum is unique with no guard
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. As the header of
 Thm_APFB07_the_cheapest_way_to_hold_a_family_is_unique_as_records_and_not_as_a_protocol lists. This
 seat's files of passes 86 and 100 for the two worlds: the four conditions the general theorems need
 are theorems there.
status: PROVED of SUPPLIED data. Consistency statements about two bindings of B07a and B07b, neither
 of which is the source's. In the world with the tie an interface is a family whose records fit the
 capacity.
consumes_inputs: none as hypotheses.
statement: for each of the two worlds,
 - every family (that fits) has an admissible protocol that keeps exactly what it needs.
 - at the protocol binding, A2's declared form holds with such a protocol realized.
 - at the protocol binding, B07b's declared form FAILS: at the family of no distinctions, doing
   nothing and a turn (or a record of the rule) both keep nothing and bill nothing.
 - on what is kept, B07b's declared form holds with no guard, and A2's with it.
not claimed: the same for two ways at a place, where the general theorems apply and are not
 instantiated; that either binding is the source's. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Theorems.Thm_APFB07_the_cheapest_way_to_hold_a_family_is_unique_as_records_and_not_as_a_protocol
import Theorems.Thm_APFPaper6_the_mark_world_meets_the_eight_declared_forms
import Theorems.Thm_APFPaper6_the_world_with_the_tie_meets_the_eight_declared_forms

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.MarkWorld

theorem every_family_has_an_admissible_protocol_that_keeps_what_it_needs (g : Fin 3)
    (S : Finset (Dist g)) :
    ∃ p : Pr g, keptP g p = S.biUnion (fam g) ∧
      APFB07a.protocolAdmissible (wholeRes g) (calibration g) (maint g) (suff g) (uses g)
        ((cap g : NNReal) : ℝ) S p := by
  obtain ⟨p, hk, hp⟩ := every_family_has_a_protocol_that_keeps_what_it_needs g S
  exact ⟨p, hk, hp, NNReal.coe_le_coe.mpr (in_budget g p.val)⟩

/-- B07a at the protocol binding: among all protocols that serve a family, one that keeps exactly
what the family needs is realized and bills least. -/
theorem at_the_protocol_binding_A2_selects_a_protocol_that_keeps_exactly_what_the_family_needs
    (g : Fin 3) :
    ∃ realized : Finset (Dist g) → Pr g, (∀ S, keptP g (realized S) = S.biUnion (fam g)) ∧
      APFB07a.A2Selection (Interface := Finset (Dist g)) (Configuration := fun _ => Pr g)
        (fun S p => APFB07a.protocolAdmissible (wholeRes g) (calibration g) (maint g) (suff g)
          (uses g) ((cap g : NNReal) : ℝ) S p)
        (fun _ p => APFB07a.protocolBill (wholeRes g) (calibration g) p) realized :=
  APFB07a.at_the_protocol_binding_a_protocol_that_keeps_exactly_what_the_family_needs_is_selected
    (wholeRes g) (calibration g) (maint g) (suff g) (uses g) (keptP g) (fam g)
    ((cap g : NNReal) : ℝ) (fun S : Finset (Dist g) => S)
    (the_bill_is_the_number_of_records_kept g) (what_is_maintained_is_what_is_kept g)
    (a_sufficient_set_holds_the_record_needed g)
    (every_family_has_an_admissible_protocol_that_keeps_what_it_needs g)

/-- B07b's declared form fails at the protocol binding: doing nothing and the turn to the next axis
both keep nothing and bill nothing. -/
theorem at_the_protocol_binding_the_unique_minimum_fails (g : Fin 3) :
    ¬ APFB07b.BWUniqueMinimum (Interface := Finset (Dist g)) (Configuration := fun _ => Pr g)
      (fun S p => APFB07a.protocolAdmissible (wholeRes g) (calibration g) (maint g) (suff g)
        (uses g) ((cap g : NNReal) : ℝ) S p)
      (fun _ p => APFB07a.protocolBill (wholeRes g) (calibration g) p) := by
  have hfin : ∀ k : Fin 3, k ≠ k + 1 := by decide
  have hkt : keptByFragments (Rec := fun _ => Rc) keptFrag g (turnNext g).2 = ∅ := by
    show (∅ : Finset Rc) ∪ ∅ = ∅
    rw [Finset.union_empty]
  have hpt : turnNext g ∈ protocols g := by
    intro r hr
    rw [hkt] at hr
    exact absurd hr (Finset.notMem_empty r)
  have hne : pOf g [] ≠ (⟨turnNext g, hpt⟩ : Pr g) := by
    intro h
    exact hfin g (congrArg (fun p : Pr g => p.val.1) h)
  refine APFB07a.at_the_protocol_binding_two_protocols_that_keep_the_same_break_the_unique_minimum
    (wholeRes g) (calibration g) (maint g) (suff g) (uses g) (keptP g) (fam g)
    ((cap g : NNReal) : ℝ) (fun S : Finset (Dist g) => S)
    (the_bill_is_the_number_of_records_kept g) (what_is_maintained_is_what_is_kept g)
    (a_sufficient_set_holds_the_record_needed g) (∅ : Finset (Dist g)) (pOf g [])
    ⟨turnNext g, hpt⟩ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ hne
  · show (∅ : Finset Rc) = (∅ : Finset (Dist g)).biUnion (fam g)
    rw [Finset.biUnion_empty]
  · intro d hd
    exact absurd hd (Finset.notMem_empty d)
  · exact NNReal.coe_le_coe.mpr (in_budget g _)
  · show keptByFragments (Rec := fun _ => Rc) keptFrag g (turnNext g).2 =
      (∅ : Finset (Dist g)).biUnion (fam g)
    rw [hkt, Finset.biUnion_empty]
  · intro d hd
    exact absurd hd (Finset.notMem_empty d)
  · exact NNReal.coe_le_coe.mpr (in_budget g _)

/-- B07b's declared form, with no guard, said of what is kept: the records a family needs are the
one cheapest set of records an admissible protocol keeps. -/
theorem on_what_is_kept_the_cheapest_way_to_hold_a_family_is_unique (g : Fin 3) :
    APFB07b.BWUniqueMinimum (Interface := Finset (Dist g)) (Configuration := fun _ => Finset Rc)
      (fun S K => ∃ p : Pr g, keptP g p = K ∧
        APFB07a.protocolAdmissible (wholeRes g) (calibration g) (maint g) (suff g) (uses g)
          ((cap g : NNReal) : ℝ) S p)
      (fun _ K => ((K.card : ℕ) : ℝ)) :=
  APFB07a.on_what_is_kept_the_minimum_is_unique (wholeRes g) (calibration g) (maint g) (suff g)
    (uses g) (keptP g) (fam g) ((cap g : NNReal) : ℝ) (fun S : Finset (Dist g) => S)
    (what_is_maintained_is_what_is_kept g) (a_sufficient_set_holds_the_record_needed g)
    (every_family_has_an_admissible_protocol_that_keeps_what_it_needs g)

/-- B07a's declared form at the same binding: the records the family needs are selected. -/
theorem on_what_is_kept_A2_selects_what_the_family_needs (g : Fin 3) :
    APFB07a.A2Selection (Interface := Finset (Dist g)) (Configuration := fun _ => Finset Rc)
      (fun S K => ∃ p : Pr g, keptP g p = K ∧
        APFB07a.protocolAdmissible (wholeRes g) (calibration g) (maint g) (suff g) (uses g)
          ((cap g : NNReal) : ℝ) S p)
      (fun _ K => ((K.card : ℕ) : ℝ)) (fun S => S.biUnion (fam g)) :=
  APFB07a.on_what_is_kept_what_the_family_needs_is_selected (wholeRes g) (calibration g) (maint g)
    (suff g) (uses g) (keptP g) (fam g) ((cap g : NNReal) : ℝ) (fun S : Finset (Dist g) => S)
    (what_is_maintained_is_what_is_kept g) (a_sufficient_set_holds_the_record_needed g)
    (every_family_has_an_admissible_protocol_that_keeps_what_it_needs g)

end APFPaper6.MarkWorld

namespace APFPaper6.TiedGrid

theorem every_family_that_fits_has_an_admissible_protocol_that_keeps_what_it_needs (C : NNReal)
    (c : Ctx)
    (i : {S : Finset (Dist c) //
      (((S.biUnion (fam c)).card : ℕ) : ℝ) ≤ ((cap C c : NNReal) : ℝ)}) :
    ∃ p : Pr c, keptP c p = i.val.biUnion (fam c) ∧
      APFB07a.protocolAdmissible (wholeRes c) (calibration c) (maint c) (suff c) (uses c)
        ((cap C c : NNReal) : ℝ) i.val p := by
  obtain ⟨p, hk, hp⟩ := every_family_has_a_protocol_that_keeps_what_it_needs c i.val
  refine ⟨p, hk, hp, ?_⟩
  show ((calibration c (wholeRes c p) : NNReal) : ℝ) ≤ ((cap C c : NNReal) : ℝ)
  rw [the_bill_is_the_number_of_records_kept, hk]
  exact i.property

/-- B07a at the protocol binding, for the families whose records fit the capacity. -/
theorem at_the_protocol_binding_A2_selects_a_protocol_that_keeps_exactly_what_the_family_needs
    (C : NNReal) (c : Ctx) :
    ∃ realized : {S : Finset (Dist c) //
        (((S.biUnion (fam c)).card : ℕ) : ℝ) ≤ ((cap C c : NNReal) : ℝ)} → Pr c,
      (∀ i, keptP c (realized i) = i.val.biUnion (fam c)) ∧
      APFB07a.A2Selection
        (Interface := {S : Finset (Dist c) //
          (((S.biUnion (fam c)).card : ℕ) : ℝ) ≤ ((cap C c : NNReal) : ℝ)})
        (Configuration := fun _ => Pr c)
        (fun i p => APFB07a.protocolAdmissible (wholeRes c) (calibration c) (maint c) (suff c)
          (uses c) ((cap C c : NNReal) : ℝ) i.val p)
        (fun _ p => APFB07a.protocolBill (wholeRes c) (calibration c) p) realized :=
  APFB07a.at_the_protocol_binding_a_protocol_that_keeps_exactly_what_the_family_needs_is_selected
    (wholeRes c) (calibration c) (maint c) (suff c) (uses c) (keptP c) (fam c)
    ((cap C c : NNReal) : ℝ)
    (fun i : {S : Finset (Dist c) //
      (((S.biUnion (fam c)).card : ℕ) : ℝ) ≤ ((cap C c : NNReal) : ℝ)} => i.val)
    (the_bill_is_the_number_of_records_kept c) (what_is_maintained_is_what_is_kept c)
    (a_sufficient_set_holds_the_record_needed c)
    (every_family_that_fits_has_an_admissible_protocol_that_keeps_what_it_needs C c)

/-- B07b's declared form fails at the protocol binding: doing nothing and a record of the rule for
the first way both keep nothing and bill nothing. -/
theorem at_the_protocol_binding_the_unique_minimum_fails (C : NNReal) (c : Ctx) :
    ¬ APFB07b.BWUniqueMinimum
      (Interface := {S : Finset (Dist c) //
        (((S.biUnion (fam c)).card : ℕ) : ℝ) ≤ ((cap C c : NNReal) : ℝ)})
      (Configuration := fun _ => Pr c)
      (fun i p => APFB07a.protocolAdmissible (wholeRes c) (calibration c) (maint c) (suff c)
        (uses c) ((cap C c : NNReal) : ℝ) i.val p)
      (fun _ p => APFB07a.protocolBill (wholeRes c) (calibration c) p) := by
  have hfin : ∀ k : Fin 3, k ≠ k + 1 := by decide
  have hkt : keptByFragments (Rec := fun _ => Rc) keptFrag c
      (Word.cons (Fr.tick1 c) (Word.nil (c.1 + 1, c.2))) = ∅ := by
    show (∅ : Finset Rc) ∪ ∅ = ∅
    rw [Finset.union_empty]
  have hpt : (⟨(c.1 + 1, c.2), Word.cons (Fr.tick1 c) (Word.nil (c.1 + 1, c.2))⟩ :
      WordFrom Fr c) ∈ protocols c := by
    intro r hr
    have hr' : r ∈ (∅ : Finset Rc) := by
      rw [← hkt]
      exact hr
    exact absurd hr' (Finset.notMem_empty r)
  have hne : pNone c ≠
      (⟨⟨(c.1 + 1, c.2), Word.cons (Fr.tick1 c) (Word.nil (c.1 + 1, c.2))⟩, hpt⟩ : Pr c) := by
    intro h
    exact hfin c.1 (congrArg (fun p : Pr c => p.val.1.1) h)
  have h0 : (((((∅ : Finset (Dist c))).biUnion (fam c)).card : ℕ) : ℝ) ≤
      ((cap C c : NNReal) : ℝ) := by
    rw [Finset.biUnion_empty, Finset.card_empty, Nat.cast_zero]
    exact NNReal.coe_nonneg _
  refine APFB07a.at_the_protocol_binding_two_protocols_that_keep_the_same_break_the_unique_minimum
    (wholeRes c) (calibration c) (maint c) (suff c) (uses c) (keptP c) (fam c)
    ((cap C c : NNReal) : ℝ)
    (fun i : {S : Finset (Dist c) //
      (((S.biUnion (fam c)).card : ℕ) : ℝ) ≤ ((cap C c : NNReal) : ℝ)} => i.val)
    (the_bill_is_the_number_of_records_kept c) (what_is_maintained_is_what_is_kept c)
    (a_sufficient_set_holds_the_record_needed c) ⟨∅, h0⟩ (pNone c)
    ⟨⟨(c.1 + 1, c.2), Word.cons (Fr.tick1 c) (Word.nil (c.1 + 1, c.2))⟩, hpt⟩
    ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ hne
  · show (∅ : Finset Rc) = (∅ : Finset (Dist c)).biUnion (fam c)
    rw [Finset.biUnion_empty]
  · intro d hd
    exact absurd hd (Finset.notMem_empty d)
  · show ((calibration c (wholeRes c (pNone c)) : NNReal) : ℝ) ≤ ((cap C c : NNReal) : ℝ)
    rw [the_bill_is_the_number_of_records_kept]
    show (((∅ : Finset Rc).card : ℕ) : ℝ) ≤ ((cap C c : NNReal) : ℝ)
    rw [Finset.card_empty, Nat.cast_zero]
    exact NNReal.coe_nonneg _
  · show keptByFragments (Rec := fun _ => Rc) keptFrag c
      (Word.cons (Fr.tick1 c) (Word.nil (c.1 + 1, c.2))) = (∅ : Finset (Dist c)).biUnion (fam c)
    rw [hkt, Finset.biUnion_empty]
  · intro d hd
    exact absurd hd (Finset.notMem_empty d)
  · show ((calibration c (wholeRes c
      (⟨⟨(c.1 + 1, c.2), Word.cons (Fr.tick1 c) (Word.nil (c.1 + 1, c.2))⟩, hpt⟩ : Pr c)) :
        NNReal) : ℝ) ≤ ((cap C c : NNReal) : ℝ)
    rw [the_bill_is_the_number_of_records_kept]
    show (((keptByFragments (Rec := fun _ => Rc) keptFrag c
      (Word.cons (Fr.tick1 c) (Word.nil (c.1 + 1, c.2)))).card : ℕ) : ℝ) ≤ _
    rw [hkt, Finset.card_empty, Nat.cast_zero]
    exact NNReal.coe_nonneg _

/-- B07b's declared form, with no guard, said of what is kept, for the families whose records fit
the capacity. -/
theorem on_what_is_kept_the_cheapest_way_to_hold_a_family_is_unique (C : NNReal) (c : Ctx) :
    APFB07b.BWUniqueMinimum
      (Interface := {S : Finset (Dist c) //
        (((S.biUnion (fam c)).card : ℕ) : ℝ) ≤ ((cap C c : NNReal) : ℝ)})
      (Configuration := fun _ => Finset Rc)
      (fun i K => ∃ p : Pr c, keptP c p = K ∧
        APFB07a.protocolAdmissible (wholeRes c) (calibration c) (maint c) (suff c) (uses c)
          ((cap C c : NNReal) : ℝ) i.val p)
      (fun _ K => ((K.card : ℕ) : ℝ)) :=
  APFB07a.on_what_is_kept_the_minimum_is_unique (wholeRes c) (calibration c) (maint c) (suff c)
    (uses c) (keptP c) (fam c) ((cap C c : NNReal) : ℝ)
    (fun i : {S : Finset (Dist c) //
      (((S.biUnion (fam c)).card : ℕ) : ℝ) ≤ ((cap C c : NNReal) : ℝ)} => i.val)
    (what_is_maintained_is_what_is_kept c) (a_sufficient_set_holds_the_record_needed c)
    (every_family_that_fits_has_an_admissible_protocol_that_keeps_what_it_needs C c)

/-- B07a's declared form at the same binding. -/
theorem on_what_is_kept_A2_selects_what_the_family_needs (C : NNReal) (c : Ctx) :
    APFB07a.A2Selection
      (Interface := {S : Finset (Dist c) //
        (((S.biUnion (fam c)).card : ℕ) : ℝ) ≤ ((cap C c : NNReal) : ℝ)})
      (Configuration := fun _ => Finset Rc)
      (fun i K => ∃ p : Pr c, keptP c p = K ∧
        APFB07a.protocolAdmissible (wholeRes c) (calibration c) (maint c) (suff c) (uses c)
          ((cap C c : NNReal) : ℝ) i.val p)
      (fun _ K => ((K.card : ℕ) : ℝ)) (fun i => i.val.biUnion (fam c)) :=
  APFB07a.on_what_is_kept_what_the_family_needs_is_selected (wholeRes c) (calibration c) (maint c)
    (suff c) (uses c) (keptP c) (fam c) ((cap C c : NNReal) : ℝ)
    (fun i : {S : Finset (Dist c) //
      (((S.biUnion (fam c)).card : ℕ) : ℝ) ≤ ((cap C c : NNReal) : ℝ)} => i.val)
    (what_is_maintained_is_what_is_kept c) (a_sufficient_set_holds_the_record_needed c)
    (every_family_that_fits_has_an_admissible_protocol_that_keeps_what_it_needs C c)

end APFPaper6.TiedGrid
