/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFB07_at_the_protocol_binding_the_cheapest_protocols_are_those_that_keep_exactly_what_the_family_needs
title: At the protocol binding the cheapest admissible protocols are exactly the ones that keep exactly what the family needs; so the ties there are the protocols that keep the same records, and cost cannot tell them apart
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. As the header of
 Thm_APFB07_the_cheapest_way_to_hold_a_family_is_unique_as_records_and_not_as_a_protocol lists, and:
 FOUNDATION_INPUTS revision 2026-11-18.3, read on the build machine on 2026-11-20: of B07a and B07b
 the name, original wording, wording reference and scope. Paper 0 v6.3.2 (sha256 begins
 599be4c4ec4c87ea), on the build machine: the sections on BW, on the canonical statement, on the
 argmin as a locator and on where the argmin applies, in full; its line on A2 at 2395 and its
 statement at 3202 in part. The pull-back seat's RULING_parts_are_configurations_2026-11-15 (first
 3800 of 5363 characters, and by search the rest), its investigation of 2026-11-15 on unit record
 cost (section 5, by search), its memo on pass 118 (section 6, by search), its ruling record of
 2026-11-18 on drafting the proposal, and its ruling record of 2026-11-20 on B03 and B05.
status: PROVED, general, from the four named conditions of pass 101 and the existence at the
 interface of an admissible protocol that keeps exactly what the family needs. No declared input is
 consumed.
consumes_inputs: none in a declared form.
statement:
 - (at_the_protocol_binding_the_minima_are_the_protocols_that_keep_exactly_what_the_family_needs)
 - (at_the_protocol_binding_two_minima_keep_the_same_records)
not claimed: that the protocol binding is the source's; what a configuration is in the source. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Theorems.Thm_APFB07_the_cheapest_way_to_hold_a_family_is_unique_as_records_and_not_as_a_protocol

set_option autoImplicit false

namespace APFB07a

section

variable {P D R Record ι : Type*} [DecidableEq Record]
variable (wholeResource : P → R) (calibration : R → NNReal)
variable (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
variable (usesToRealize : P → D → Set Record → Prop)
variable (keptP : P → Finset Record) (fam : D → Finset Record) (C : ℝ) (famOf : ι → Finset D)

/-- At the protocol binding a protocol is a minimum exactly when it is admissible and keeps exactly
the records the family needs. -/
theorem at_the_protocol_binding_the_minima_are_the_protocols_that_keep_exactly_what_the_family_needs
    (hbill : ∀ p, (calibration (wholeResource p) : ℝ) = ((keptP p).card : ℝ))
    (hmaint : ∀ p, maintained p = (↑(keptP p) : Set Record))
    (hsuff : ∀ p sigma d, sufficient p sigma d → (↑(fam d) : Set Record) ⊆ sigma)
    (i : ι)
    (havail : ∃ p, keptP p = (famOf i).biUnion fam ∧
      protocolAdmissible wholeResource calibration maintained sufficient usesToRealize C
        (famOf i) p)
    (r : P) :
    APFB07b.IsMinimum
        (fun p => protocolAdmissible wholeResource calibration maintained sufficient
          usesToRealize C (famOf i) p)
        (fun p => protocolBill wholeResource calibration p) r ↔
      protocolAdmissible wholeResource calibration maintained sufficient usesToRealize C
        (famOf i) r ∧ keptP r = (famOf i).biUnion fam := by
  constructor
  · rintro ⟨hadm, hmin⟩
    obtain ⟨p, hk, hp⟩ := havail
    refine ⟨hadm, ?_⟩
    have hsub := a_server_keeps_what_its_family_needs maintained sufficient usesToRealize keptP
      fam hmaint hsuff r (famOf i) hadm.1
    have hle : (calibration (wholeResource r) : ℝ) ≤ (calibration (wholeResource p) : ℝ) :=
      hmin p hp
    rw [hbill r, hbill p, hk] at hle
    exact (Finset.eq_of_subset_of_card_le hsub (Nat.cast_le.mp hle)).symm
  · rintro ⟨hadm, hk⟩
    refine ⟨hadm, fun H hH => ?_⟩
    have h1 : protocolBill wholeResource calibration r =
        ((((famOf i).biUnion fam).card : ℕ) : ℝ) := by
      show (calibration (wholeResource r) : ℝ) = _
      rw [hbill, hk]
    show protocolBill wholeResource calibration r ≤ protocolBill wholeResource calibration H
    rw [h1]
    exact an_admissible_protocol_bills_at_least_what_the_family_needs wholeResource calibration
      maintained sufficient usesToRealize keptP fam hbill hmaint hsuff H (famOf i) hH.1

/-- So two minima at the protocol binding keep the same records. -/
theorem at_the_protocol_binding_two_minima_keep_the_same_records
    (hbill : ∀ p, (calibration (wholeResource p) : ℝ) = ((keptP p).card : ℝ))
    (hmaint : ∀ p, maintained p = (↑(keptP p) : Set Record))
    (hsuff : ∀ p sigma d, sufficient p sigma d → (↑(fam d) : Set Record) ⊆ sigma)
    (i : ι)
    (havail : ∃ p, keptP p = (famOf i).biUnion fam ∧
      protocolAdmissible wholeResource calibration maintained sufficient usesToRealize C
        (famOf i) p)
    (r s : P)
    (hr : APFB07b.IsMinimum
      (fun p => protocolAdmissible wholeResource calibration maintained sufficient
        usesToRealize C (famOf i) p)
      (fun p => protocolBill wholeResource calibration p) r)
    (hs : APFB07b.IsMinimum
      (fun p => protocolAdmissible wholeResource calibration maintained sufficient
        usesToRealize C (famOf i) p)
      (fun p => protocolBill wholeResource calibration p) s) :
    keptP r = keptP s := by
  have h1 := (at_the_protocol_binding_the_minima_are_the_protocols_that_keep_exactly_what_the_family_needs
    wholeResource calibration maintained sufficient usesToRealize keptP fam C famOf hbill hmaint
    hsuff i havail r).mp hr
  have h2 := (at_the_protocol_binding_the_minima_are_the_protocols_that_keep_exactly_what_the_family_needs
    wholeResource calibration maintained sufficient usesToRealize keptP fam C famOf hbill hmaint
    hsuff i havail s).mp hs
  rw [h1.2, h2.2]

end

end APFB07a
