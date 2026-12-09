/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-17; not
 gated, not reviewed, not released, not built on the build machine, in no bundle)
name: APFPaper1_what_drawing_is_keeping_gives
title: What the candidate "to draw a distinction is to keep its record, at epsilon", typed on protocols, gives of B06's sentences: 9, 10, 11 and 13, the floor on keeping a record without B05, B03 with a uniform bound, and 7 and 8 where a protocol keeps exactly what a family needs
inputs_revision: 2026-11-17.4
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-17 22:12 HST: "Yes, exactly", in answer to "Is \"to draw a distinction is to
 keep its record\" the primitive you have in mind?"
 (RULING_to_draw_a_distinction_is_to_keep_its_record_2026-11-17). Consulted: as listed in
 Def_APFPaper1_DrawingIsKeeping. Existing Lean used: the typed candidates for B06's sentences
 (KeepingNothingFree, HoldingNothingFree, EveryRecordIsNeededForATestedFamily, IsOccupantOf,
 OccupantHoldsWithParts, OccupantHoldsWithPartsAtUnit, OccupantStatementInFull), familyCost_le_bill,
 needed_for_family_of_sourceNeeds.
standing: ORDINARY MATHEMATICS ON SUPPLIED DATA. The candidate is this seat's typing of the primitive the
 author named; it is NOT RULED and not an input. Every theorem here is "if the candidate, then".
statement, with the candidate's three clauses named: (K) keeping the needed records draws the family;
 (R) every record kept is needed by a nonempty tested family the protocol draws; (E) the bill is epsilon
 for each record kept and nothing else.
 - (keepingNothingFree_of_bill) (E) gives B06's sentence 11 on protocols.
 - (holdingNothingFree_of_bill) (E), with some protocol that keeps no record, gives sentence 10.
 - (bill_ge_eps_of_keeps) (E) gives the floor on keeping a record: no B05, no condition.
 - (family_reading_of_drawn) (R), with every protocol within the budget, gives sentence 13 in the family
   reading.
 - (every_distinction_has_a_record) (K), with B03's declared form and sentence 10: every distinction
   needs some record.
 - (singleton_cost_ge_eps) (E), where every distinction needs some record and is drawn by some protocol:
   every single distinction costs at least epsilon. So B03's declared form, with a uniform bound.
 - (isOccupantOf_of_exact_keeper) (K) and (E): a protocol that maintains exactly the records a family
   needs is an occupant of it: it draws it, keeps nothing more, bills the cost of those records, and no
   protocol that draws the family bills less.
 - (occupant_statement_of_exact_keepers) (K), (E), a protocol that keeps no record, and for the family
   and each nonempty part of it a protocol that maintains exactly what it needs: the occupant statement
   in full, sentences 7 to 10.
what it does not reach:
 - Sentence 12. Nothing here speaks of words, steps or states.
 - Sentence 6 (what a set of records is sufficient for does not depend on the protocol).
 - That some protocol maintains exactly what a family needs. It is assumed where 7 and 8 are derived;
   it is the author's reading of 2026-11-14, not an input and not a consequence of the candidate.
 - That the empty set of records is sufficient for no distinction: the candidate speaks of drawing, not
   of sufficiency alone.
 - B05's declared form. Not attempted here.
not claimed: that B06 reduces to the candidate; that the candidate is true of the physical data.
 - No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
   is derived.
axioms: within propext, Classical.choice, Quot.sound. No sorry.
-/
import Definitions.Def_APFPaper1_DrawingIsKeeping
import Theorems.Thm_APFPaper1_the_sentence_on_records_with_joint_records
import Theorems.Thm_APFPaper1_keeping_nothing_costs_nothing
import Theorems.Thm_APFPaper1_occupant_at_unit_cost
import Theorems.Thm_APFB06_worlds_against_the_occupant_statement

set_option autoImplicit false

open APFPaper1.Continuation APFPaper5.K1

namespace APFPaper1.Source

section
variable {D P R Record : Type*}
variable (wholeResource : P → R) (calibration : R → NNReal) (maintained : P → Set Record)
  (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)

/-- (E) gives "A process that keeps no record costs nothing", on protocols. -/
theorem keepingNothingFree_of_bill (kept : P → Finset Record) (eps : ℝ)
    (h : BillIsEpsilonPerRecord wholeResource calibration maintained kept eps) :
    KeepingNothingFree wholeResource calibration maintained := by
  intro p hp
  have hk : kept p = ∅ := by
    have h1 : (↑(kept p) : Set Record) = ∅ := by
      rw [← h.1 p]
      exact hp
    exact Finset.coe_eq_empty.mp h1
  rw [h.2 p, hk, Finset.card_empty]
  simp

/-- (E), with some protocol that keeps no record, gives "Holding nothing costs nothing". -/
theorem holdingNothingFree_of_bill (kept : P → Finset Record) (eps : ℝ)
    (h : BillIsEpsilonPerRecord wholeResource calibration maintained kept eps)
    (p0 : P) (hp0 : maintained p0 = ∅) :
    HoldingNothingFree wholeResource calibration maintained :=
  ⟨p0, hp0, keepingNothingFree_of_bill wholeResource calibration maintained kept eps h p0 hp0⟩

/-- (E) gives the floor on keeping a record, with no use of B05. -/
theorem bill_ge_eps_of_keeps (kept : P → Finset Record) (eps : ℝ)
    (h : BillIsEpsilonPerRecord wholeResource calibration maintained kept eps) (heps : 0 ≤ eps)
    (p : P) (hne : (maintained p).Nonempty) :
    eps ≤ (calibration (wholeResource p) : ℝ) := by
  have hk : (kept p).Nonempty := by
    rw [h.1 p] at hne
    exact Finset.coe_nonempty.mp hne
  have hc : (1 : ℝ) ≤ ((kept p).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hk
  rw [h.2 p]
  exact le_mul_of_one_le_right heps hc

/-- (R), with every protocol within the budget, gives the sentence on records in the family reading. -/
theorem family_reading_of_drawn (tested : D → Prop) (C : ℝ)
    (hdrawn : EveryRecordIsDrawn maintained sufficient usesToRealize tested)
    (hbudget : ∀ p : P, (calibration (wholeResource p) : ℝ) ≤ C) :
    EveryRecordIsNeededForATestedFamily wholeResource calibration maintained sufficient
      usesToRealize tested C := by
  intro p r hr
  obtain ⟨S, hne, ht, hserve, hneed⟩ := hdrawn p r hr
  refine ⟨S, hne, ht, ⟨⟨p, hserve⟩, ?_⟩, hserve, ?_⟩
  · exact le_trans (familyCost_le_bill wholeResource calibration maintained sufficient
      usesToRealize S p hserve) (hbudget p)
  · exact needed_for_family_of_sourceNeeds maintained sufficient usesToRealize p r S hneed

/-- (K), with B03's declared form and holding nothing free: every distinction needs some record. -/
theorem every_distinction_has_a_record
    (hkd : KeepingDraws maintained sufficient usesToRealize)
    (hB03 : ∀ d : D,
      0 < familyCost wholeResource calibration maintained sufficient usesToRealize {d})
    (hfree : HoldingNothingFree wholeResource calibration maintained) (d : D) :
    (sourceNeeds maintained sufficient usesToRealize ({d} : Finset D)).Nonempty := by
  by_contra hne
  obtain ⟨p0, _, hb⟩ := hfree
  have hempty : sourceNeeds maintained sufficient usesToRealize ({d} : Finset D) = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp hne
  have hserve := hkd p0 {d} (by rw [hempty]; exact Set.empty_subset _)
  have h1 := familyCost_le_bill wholeResource calibration maintained sufficient usesToRealize {d}
    p0 hserve
  have h2 := hB03 d
  linarith

/-- (E), where every distinction needs some record and is drawn by some protocol: every single
distinction costs at least epsilon. -/
theorem singleton_cost_ge_eps (kept : P → Finset Record) (eps : ℝ)
    (h : BillIsEpsilonPerRecord wholeResource calibration maintained kept eps) (heps : 0 ≤ eps)
    (hrec : ∀ d : D, (sourceNeeds maintained sufficient usesToRealize ({d} : Finset D)).Nonempty)
    (hfeas : ∀ d : D, familyFeasible maintained sufficient usesToRealize {d}) (d : D) :
    eps ≤ familyCost wholeResource calibration maintained sufficient usesToRealize {d} := by
  unfold familyCost
  apply le_csInf
  · obtain ⟨p, hp⟩ := hfeas d
    exact ⟨_, p, hp, rfl⟩
  · rintro c ⟨p, hp, rfl⟩
    obtain ⟨r, hr⟩ := hrec d
    exact bill_ge_eps_of_keeps wholeResource calibration maintained kept eps h heps p ⟨r, hr p hp⟩

/-- (K) and (E): a protocol that maintains exactly the records a family needs is an occupant of it. -/
theorem isOccupantOf_of_exact_keeper (kept : P → Finset Record) (eps : ℝ)
    (hkd : KeepingDraws maintained sufficient usesToRealize)
    (h : BillIsEpsilonPerRecord wholeResource calibration maintained kept eps) (heps : 0 ≤ eps)
    (p : P) (S : Finset D)
    (hexact : maintained p = sourceNeeds maintained sufficient usesToRealize S) :
    IsOccupantOf wholeResource calibration maintained sufficient usesToRealize
      (fun _ : Record => eps) p S := by
  refine ⟨hkd p S hexact.symm.subset, hexact.subset, ⟨kept p, (h.1 p).symm, ?_⟩, fun q hq => ?_⟩
  · rw [h.2 p]
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · have hsub : kept p ⊆ kept q := by
      intro a ha
      have h1 : a ∈ maintained p := by
        rw [h.1 p]
        exact Finset.mem_coe.mpr ha
      rw [hexact] at h1
      have h2 : a ∈ maintained q := h1 q hq
      rw [h.1 q] at h2
      exact Finset.mem_coe.mp h2
    rw [h.2 p, h.2 q]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hsub) heps

/-- (K), (E), a protocol that keeps no record, and exact keepers for the family and its nonempty parts:
the occupant statement in full. -/
theorem occupant_statement_of_exact_keepers (kept : P → Finset Record) (eps : ℝ)
    (hkd : KeepingDraws maintained sufficient usesToRealize)
    (h : BillIsEpsilonPerRecord wholeResource calibration maintained kept eps) (heps : 0 < eps)
    (p0 : P) (hp0 : maintained p0 = ∅) (p : P) (S0 : Finset D)
    (hexact : maintained p = sourceNeeds maintained sufficient usesToRealize S0)
    (hparts : ∀ S : Finset D, S ⊆ S0 → S.Nonempty →
      ∃ q : P, maintained q = sourceNeeds maintained sufficient usesToRealize S) :
    OccupantStatementInFull wholeResource calibration maintained sufficient usesToRealize
      (fun _ : Record => eps) eps p S0 := by
  refine ⟨⟨⟨?_, fun S hS hne => ?_⟩, heps, fun _ _ => rfl⟩, ?_⟩
  · exact isOccupantOf_of_exact_keeper wholeResource calibration maintained sufficient usesToRealize
      kept eps hkd h heps.le p S0 hexact
  · obtain ⟨q, hq⟩ := hparts S hS hne
    exact ⟨q, isOccupantOf_of_exact_keeper wholeResource calibration maintained sufficient
      usesToRealize kept eps hkd h heps.le q S hq⟩
  · exact holdingNothingFree_of_bill wholeResource calibration maintained kept eps h p0 hp0

end

end APFPaper1.Source
