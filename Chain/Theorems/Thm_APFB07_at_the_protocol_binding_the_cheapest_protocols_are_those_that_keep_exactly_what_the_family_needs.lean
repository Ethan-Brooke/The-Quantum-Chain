/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFB07_at_the_protocol_binding_the_cheapest_protocols_are_those_that_keep_exactly_what_the_family_needs
title: At the protocol binding the cheapest admissible protocols are exactly the ones that keep exactly what the family needs; so the ties there are the protocols that keep the same records, and cost cannot tell them apart
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 8193618af545995d150a937efc1a484168a4bd4ab60d6e89c5a314f12abaceac), kept in Old/ as
 Thm_APFB07_at_the_protocol_binding_the_cheapest_protocols_are_those_that_keep_exactly_what_the_family_needs_pre-restating_v189_2026-11-21.lean.
 No declaration is changed. THE RESTATED BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not
 reviewed, not released.
 Changed in this header: the revision named on the inputs_revision line, which was 2026-11-18.3, and this
 entry. Nothing else.
 WHAT WAS INSTALLED SINCE 2026-11-18.3, in the words of the installed file (FOUNDATION_INPUTS revision
 2026-11-20.2, sha256 05c831bf6e786f168d9a9f0bb366b496388bd049960e9df3ca0acad8680d6252, revision_history,
 field "change"):
 - 2026-11-20.2: "Four items. (1) B06: after its first four sentences, six sentences are replaced by four and
 three are kept word for word, with amendment_20261120; the new sentences are: "To draw a distinction is to
 keep its record: each distinction has one record, the same in every protocol, and a protocol draws the
 distinction exactly when it keeps that record." "Every process pays epsilon for each record it keeps, and
 nothing else, where epsilon is positive and fixed by the context." "In every context some protocol draws no
 distinction." "The occupant draws exactly its family, and every part of that family is drawn alone by some
 protocol." (2) B03 is retired as an input and kept as a derived statement; its entry moves word for word to
 historical_identifiers. (3) B05 likewise. (4) B07a and B07b each gain a note,
 note_20261120_protocol_binding; their wording, scope and forms are unchanged. B01, B02 and B04 are
 unchanged. The commitments are six: B01, B02, B04, B06, B07a, B07b. These are the four items of proposed
 revision 2026-11-18.1, which was drafted against revision 2026-11-17.4 and never installed, drawn again on
 revision 2026-11-18.3 with one word changed: the third new sentence says "process" where it said "protocol".
 A first redrawing, proposed revision 2026-11-20.1, was not installed and is superseded by this one; no
 sentence of any commitment differs between the two."
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 5 modules of the two
 seats and the repository. Declared-input modules among them: Def_APF_B07a_DeclaredInput,
 Def_APF_B07b_DeclaredInput. B07a (A2): wording, scope and form unchanged; it gained a note at 2026-11-20.2
 (note_20261120_protocol_binding). The installed file gives its formal_fidelity_status as
 "NOT_CERTIFIED_BY_THIS_RECORD_CORRECTION": the formal fidelity of A2 is NOT CERTIFIED. B07b: wording and
 scope unchanged; it gained a note at 2026-11-20.2 (note_20261120_protocol_binding). The installed file gives
 its formal_fidelity_status as "NOT_CERTIFIED_BY_THIS_RECORD_CORRECTION". 2 of the 5 are files of the two
 seats named for an input (Def_APFB.. or Thm_APFB..): drafts that type a sentence, a reading or a supplied
 world. This entry does not say that any of them is the form of an input.
 HOW TO READ THE REST OF THIS HEADER: it is left as written against revision 2026-11-18.3. Where it names
 2026-11-18.3 or an earlier revision as the one in force, counts eight commitments or eight declared forms,
 calls B03 or B05 an input, speaks of B06 by sentences as they then stood, or says that a wording or a
 revision now in the list above is proposed or not installed: that was so when it was written and is to be
 read against the list above.
 NOT SAID BY THIS ENTRY: that any theorem of this file follows from the inputs at revision 2026-11-20.2, or
 that a supplied world of this file is a world of them. Each theorem stands as before, on its named
 hypotheses or on its supplied world. The gate policy in force (2026-11-20.inputs.1, sha256
 5e9f3ec3cfa6c9a0a0b28549d13370c31ef78de38272ac6391efeac472f9a4aa) says of earlier acceptances: "immutable;
 dependency compatibility must be established separately; no stale-basis waiver". This entry establishes no
 such compatibility. Proposed revision 2026-11-20.3 is NOT installed. No lane; no claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived.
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
