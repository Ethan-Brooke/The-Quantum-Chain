/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFB06_the_proposed_form_of_the_reduced_B06_and_what_it_gives
title: What the proposed declared form of the reduced B06 gives: the present form of 2026-09-14; the pull-back seat's joined form of its three record sentences; and, of the sentences the reduction retires, the occupant statement in full, that holding nothing costs nothing, that a protocol keeping no record costs nothing, and the family reading where every protocol is in budget
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. As listed in Def_APF_B06_DeclaredInput_r2_proposed. The pull-back seat's
 Thm_APFPaper1_what_drawing_is_keeping_gives and Thm_APFPaper1_the_occupant_statement_from_the_one_item,
 in this tree with their bytes unchanged; the statements of the theorems used were read, their proofs
 were not. They are imported and applied, not re-proved.
status: PROVED, of a PROPOSED form. Every theorem here has the proposed form as its hypothesis. No
 declared input is consumed: the proposed form is not a declared form and no input is installed in
 it. NOT shown: that any world on file meets the proposed form.
consumes_inputs: none.
statement:
 - (the_proposed_form_gives_the_form_of_2026_09_14) the proposal only adds to the present form.
 - (keeping_draws_of_one_record_each) the typing of sentence 5 used here gives the typing the
   pull-back seat's theorems use.
 - (the_proposed_form_gives_drawing_is_keeping) so in every context its joined form of sentences 5 to
   7 holds.
 - (the_proposed_form_gives_the_occupant_statement_in_full) the occupant statement of the present B06
   holds of the named alignment and its whole protocol, each record costing epsilon.
 - (the_proposed_form_gives_that_holding_nothing_costs_nothing,
   the_proposed_form_gives_that_a_protocol_keeping_no_record_costs_nothing,
   the_proposed_form_gives_the_family_reading_where_every_protocol_is_in_budget) three more of the
   present sentences, in the pull-back seat's candidate forms.
not claimed: that the proposed form is faithful to the sentences; that it holds in any world; the two
 sentences on processes; the sufficiency sentence of the present B06; that B03 or B05 follows. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APF_B06_DeclaredInput_r2_proposed
import Theorems.Thm_APFPaper1_the_occupant_statement_from_the_one_item

set_option autoImplicit false

namespace APFB06

/-- Where each distinction has one record and a protocol draws it exactly when it keeps that record,
a protocol that keeps what a family needs draws the family. -/
theorem keeping_draws_of_one_record_each {D P Record : Type*} (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (h : APFPaper1.Source.OneRecordEach maintained sufficient usesToRealize) :
    APFPaper1.Source.KeepingDraws maintained sufficient usesToRealize := by
  obtain ⟨recordOf, hrec⟩ := h
  intro p S hneeds d hd
  apply (hrec p d).mpr
  intro a ha
  apply hneeds
  show ∀ q : P, APFPaper5.K1.SourceServes maintained sufficient usesToRealize q S →
    a ∈ maintained q
  intro q hq
  exact (hrec q d).mp (hq d hd) ha

section

variable {Context : Type*} {Raw FullProcess Resource Record : Context → Type*}
variable (Cont : (g : Context) → Raw g → FullProcess g → Prop)
variable (D : (g : Context) → Set (APFB01.PhysicalState (Cont g) → Bool))
variable (protocols : (g : Context) → Set (FullProcess g))
variable (J : (g : Context) → Finset (Task (Cont g) (D g)) → Set {p // p ∈ protocols g})
variable (wholeResource : (g : Context) → {p // p ∈ protocols g} → Resource g)
variable (calibration : (g : Context) → Resource g → NNReal)
variable (C : Context → NNReal)
variable (actualJoint : Set (Sigma fun g => OriginalAlignment (Cont g) (D g)))
variable (maintained : (g : Context) → {p // p ∈ protocols g} → Set (Record g))
variable (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
  Task (Cont g) (D g) → Prop)
variable (usesToRealize : (g : Context) → {p // p ∈ protocols g} → Task (Cont g) (D g) →
  Set (Record g) → Prop)
variable (tested : (g : Context) → Task (Cont g) (D g) → Prop)
variable (epsilon : Context → ℝ)

/-- The proposed form gives the present declared form: it only adds. -/
theorem the_proposed_form_gives_the_form_of_2026_09_14
    (h : AmendedB06_20261118_proposed Cont D protocols J wholeResource calibration C actualJoint
      maintained sufficient usesToRealize tested epsilon) :
    AmendedB06_20260914 Cont D protocols J wholeResource calibration C actualJoint := by
  obtain ⟨⟨o, ho, hne, hcost, p, hp, hx, _, _⟩, _⟩ := h
  exact ⟨o, ho, hne, hcost, p, hp, hx⟩

/-- In every context the pull-back seat's joined form of sentences 5 to 7 holds. -/
theorem the_proposed_form_gives_drawing_is_keeping
    (h : AmendedB06_20261118_proposed Cont D protocols J wholeResource calibration C actualJoint
      maintained sufficient usesToRealize tested epsilon) (g : Context) :
    ∃ kept : {p // p ∈ protocols g} → Finset (Record g),
      APFPaper1.Source.DrawingIsKeeping (wholeResource g) (calibration g) (maintained g)
        (sufficient g) (usesToRealize g) (tested g) kept (epsilon g) := by
  obtain ⟨_, hall⟩ := h
  obtain ⟨h1, h2, ⟨heps, kept, hbill⟩, _⟩ := hall g
  exact ⟨kept, keeping_draws_of_one_record_each _ _ _ h1, h2, heps, hbill⟩

/-- The occupant statement of the present B06, in the pull-back seat's candidate form, holds of the
named alignment and its whole protocol, with each record costing epsilon. -/
theorem the_proposed_form_gives_the_occupant_statement_in_full
    (h : AmendedB06_20261118_proposed Cont D protocols J wholeResource calibration C actualJoint
      maintained sufficient usesToRealize tested epsilon) :
    ∃ o : Sigma fun g => OriginalAlignment (Cont g) (D g), o ∈ actualJoint ∧
      ∃ p : {p // p ∈ protocols o.1}, p ∈ J o.1 o.2.carried ∧
        APFPaper1.Source.OccupantStatementInFull (wholeResource o.1) (calibration o.1)
          (maintained o.1) (sufficient o.1) (usesToRealize o.1)
          (fun _ : Record o.1 => epsilon o.1) (epsilon o.1) p o.2.carried := by
  obtain ⟨⟨o, ho, _, _, p, hp, _, hdraws, hparts⟩, hall⟩ := h
  obtain ⟨h1, h2, ⟨heps, kept, hbill⟩, _⟩ := hall o.1
  exact ⟨o, ho, p, hp,
    APFPaper1.Source.occupant_statement_of_parts_drawn_alone (wholeResource o.1) (calibration o.1)
      (maintained o.1) (sufficient o.1) (usesToRealize o.1) (tested o.1) kept (epsilon o.1)
      ⟨keeping_draws_of_one_record_each _ _ _ h1, h2, heps, hbill⟩ p o.2.carried hdraws hparts⟩

/-- Holding nothing costs nothing, in every context. -/
theorem the_proposed_form_gives_that_holding_nothing_costs_nothing
    (h : AmendedB06_20261118_proposed Cont D protocols J wholeResource calibration C actualJoint
      maintained sufficient usesToRealize tested epsilon) (g : Context) :
    APFPaper1.Source.HoldingNothingFree (wholeResource g) (calibration g) (maintained g) := by
  obtain ⟨_, hall⟩ := h
  obtain ⟨_, h2, ⟨_, kept, hbill⟩, q0, hq0⟩ := hall g
  exact APFPaper1.Source.holdingNothingFree_of_bill (wholeResource g) (calibration g)
    (maintained g) kept (epsilon g) hbill q0
    (APFPaper1.Source.keeps_nothing_of_draws_nothing (maintained g) (sufficient g)
      (usesToRealize g) (tested g) h2 q0 hq0)

/-- A protocol that keeps no record costs nothing, in every context: on protocols, the kept sentence
on processes follows from sentence 7. -/
theorem the_proposed_form_gives_that_a_protocol_keeping_no_record_costs_nothing
    (h : AmendedB06_20261118_proposed Cont D protocols J wholeResource calibration C actualJoint
      maintained sufficient usesToRealize tested epsilon) (g : Context) :
    APFPaper1.Source.KeepingNothingFree (wholeResource g) (calibration g) (maintained g) := by
  obtain ⟨_, hall⟩ := h
  obtain ⟨_, _, ⟨_, kept, hbill⟩, _⟩ := hall g
  exact APFPaper1.Source.keepingNothingFree_of_bill (wholeResource g) (calibration g)
    (maintained g) kept (epsilon g) hbill

/-- Where every protocol of a context bills at most a given budget, the family reading of the
sentence on every record kept holds there, in the pull-back seat's candidate form. -/
theorem the_proposed_form_gives_the_family_reading_where_every_protocol_is_in_budget
    (h : AmendedB06_20261118_proposed Cont D protocols J wholeResource calibration C actualJoint
      maintained sufficient usesToRealize tested epsilon) (g : Context) (budget : ℝ)
    (hbudget : ∀ p : {p // p ∈ protocols g}, (calibration g (wholeResource g p) : ℝ) ≤ budget) :
    APFPaper1.Source.EveryRecordIsNeededForATestedFamily (wholeResource g) (calibration g)
      (maintained g) (sufficient g) (usesToRealize g) (tested g) budget := by
  obtain ⟨_, hall⟩ := h
  obtain ⟨_, h2, _, _⟩ := hall g
  exact APFPaper1.Source.family_reading_of_drawn (wholeResource g) (calibration g) (maintained g)
    (sufficient g) (usesToRealize g) (tested g) budget h2 hbudget

end

end APFB06
