/-
CORRECTED 2026-11-20 (pass 104) by the seat that wrote this file. Only this block is new. The original
header below it and all code are unchanged. Where the original header differs from this block, this
block governs. Pre-correction copy: Old/Thm_APFB07_the_cheapest_way_to_hold_a_family_is_unique_as_records_and_not_as_a_protocol_pre-correction_2026-11-20.lean,
sha256 85d518fb387a77174a98b8c508f02283b61cc8a8164ee2ea1a9a776e63b21a4a (the file of bundles v117 to v119).
 - Def_APFB07a_ProtocolBinding IS THIS SEAT'S OWN FILE, of 2026-11-13 (session EthanBrooke-01WrrBvu).
   It is NOT the pull-back seat's. That seat's file of its pass 118,
   Thm_APFPaper1_the_other_inputs_against_the_one_item, imports it and uses it. So the line below that
   calls it the pull-back seat's is WRONG.
 - THE AUTHOR AFFIRMED THIS BINDING as A2's domain and price on 2026-11-13 at 16:14 HST: "Yes protocol is
   binding, at the interface it's the occupants alignment as determined by the protocol?"
   (RULING_A2_protocol_binding_2026-11-13). The original header below does not say so. How that word
   and his word of 2026-11-20 10:42 HST stand together is his to say.
 - Record:
   CORRECTION_the_protocol_binding_is_this_seats_own_and_the_author_affirmed_it_on_2026-11-13_2026-11-20.
 - Unchanged: every statement and every proof; no lane; no claim that the transfer is forced, that the
   carrier gap is closed or narrowed, or that Born is derived.
---- original header (pass 101, 2026-11-20) follows ----
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFB07_the_cheapest_way_to_hold_a_family_is_unique_as_records_and_not_as_a_protocol
title: B07a and B07b with more than one admissible configuration: at the protocol binding A2 selects a protocol that keeps exactly what the family needs and the unique minimum fails wherever two protocols keep the same; said of what is kept, the minimum is unique with no guard
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The pull-back seat's Def_APFB07a_ProtocolBinding (Serves, protocolBill,
 protocolAdmissible), in this tree with its bytes unchanged, read in full and imported: the binding
 here is that seat's. Its Thm_APFPaper1_the_other_inputs_against_the_one_item (pass 118), read on
 the build machine: its imports and the statements and proofs of A2_at_the_protocol_binding_of_the_one_item
 and BW_at_the_protocol_binding_of_the_one_item. That file is not in this tree and is not imported;
 its second theorem needs that no two protocols keep the same records, which fails wherever a
 protocol is a word. Def_APF_B07a_DeclaredInput and Def_APF_B07b_DeclaredInput, in full. The
 author's ruling of 2026-11-20 09:53 HST, that a record a process keeps twice is paid for once.
status: PROVED, general, from four NAMED CONDITIONS on supplied data: the bill of a protocol is the
 number of records it keeps; what a protocol maintains is what it keeps; a set of records sufficient
 for a distinction holds the records the distinction needs; and at each interface some admissible
 protocol keeps exactly the records the family needs. They are the conditions pass 86 used for the
 family cost. No declared input is consumed.
consumes_inputs: none in a declared form.
statement:
 - (a_server_keeps_what_its_family_needs, an_admissible_protocol_bills_at_least_what_the_family_needs)
 - (at_the_protocol_binding_a_protocol_that_keeps_exactly_what_the_family_needs_is_selected) B07a's
   declared form, with every admissible protocol a configuration.
 - (at_the_protocol_binding_two_protocols_that_keep_the_same_break_the_unique_minimum) B07b's
   declared form fails there.
 - (on_what_is_kept_the_minimum_is_unique, on_what_is_kept_what_the_family_needs_is_selected) with a
   configuration the set of records an admissible protocol keeps, B07b's declared form holds with no
   guard, and B07a's with it.
not claimed: that either binding is the source's; that the guard on B07b is "no two protocols keep
 the same". No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APFB07a_ProtocolBinding
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.NNReal.Basic

set_option autoImplicit false

namespace APFB07a

section

variable {P D R Record ι : Type*} [DecidableEq Record]
variable (wholeResource : P → R) (calibration : R → NNReal)
variable (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
variable (usesToRealize : P → D → Set Record → Prop)
variable (keptP : P → Finset Record) (fam : D → Finset Record) (C : ℝ) (famOf : ι → Finset D)

/-- A protocol that serves a family keeps the records the family needs. -/
theorem a_server_keeps_what_its_family_needs
    (hmaint : ∀ p, maintained p = (↑(keptP p) : Set Record))
    (hsuff : ∀ p sigma d, sufficient p sigma d → (↑(fam d) : Set Record) ⊆ sigma)
    (p : P) (S : Finset D) (hserve : Serves maintained sufficient usesToRealize S p) :
    S.biUnion fam ⊆ keptP p := by
  intro r hr
  obtain ⟨d, hd, hrd⟩ := Finset.mem_biUnion.mp hr
  obtain ⟨sigma, hs, hsf, _⟩ := hserve d hd
  have h := hs (hsuff p sigma d hsf (Finset.mem_coe.mpr hrd))
  rw [hmaint] at h
  exact Finset.mem_coe.mp h

/-- A protocol that serves a family bills at least the number of records the family needs. -/
theorem an_admissible_protocol_bills_at_least_what_the_family_needs
    (hbill : ∀ p, (calibration (wholeResource p) : ℝ) = ((keptP p).card : ℝ))
    (hmaint : ∀ p, maintained p = (↑(keptP p) : Set Record))
    (hsuff : ∀ p sigma d, sufficient p sigma d → (↑(fam d) : Set Record) ⊆ sigma)
    (p : P) (S : Finset D) (hserve : Serves maintained sufficient usesToRealize S p) :
    (((S.biUnion fam).card : ℕ) : ℝ) ≤ protocolBill wholeResource calibration p := by
  show (((S.biUnion fam).card : ℕ) : ℝ) ≤ (calibration (wholeResource p) : ℝ)
  rw [hbill p]
  exact Nat.cast_le.mpr (Finset.card_le_card
    (a_server_keeps_what_its_family_needs maintained sufficient usesToRealize keptP fam hmaint
      hsuff p S hserve))

/-- B07a at the protocol binding, every admissible protocol a configuration: a protocol that keeps
exactly what the family needs is admissible and bills least. -/
theorem at_the_protocol_binding_a_protocol_that_keeps_exactly_what_the_family_needs_is_selected
    (hbill : ∀ p, (calibration (wholeResource p) : ℝ) = ((keptP p).card : ℝ))
    (hmaint : ∀ p, maintained p = (↑(keptP p) : Set Record))
    (hsuff : ∀ p sigma d, sufficient p sigma d → (↑(fam d) : Set Record) ⊆ sigma)
    (havail : ∀ i, ∃ p, keptP p = (famOf i).biUnion fam ∧
      protocolAdmissible wholeResource calibration maintained sufficient usesToRealize C
        (famOf i) p) :
    ∃ realized : ι → P, (∀ i, keptP (realized i) = (famOf i).biUnion fam) ∧
      A2Selection (Interface := ι) (Configuration := fun _ => P)
        (fun i p => protocolAdmissible wholeResource calibration maintained sufficient
          usesToRealize C (famOf i) p)
        (fun _ p => protocolBill wholeResource calibration p) realized := by
  refine ⟨fun i => Classical.choose (havail i), fun i => (Classical.choose_spec (havail i)).1,
    fun i => ⟨(Classical.choose_spec (havail i)).2, fun G hG => ?_⟩⟩
  have h1 : protocolBill wholeResource calibration (Classical.choose (havail i)) =
      ((((famOf i).biUnion fam).card : ℕ) : ℝ) := by
    show (calibration (wholeResource (Classical.choose (havail i))) : ℝ) = _
    rw [hbill, (Classical.choose_spec (havail i)).1]
  show protocolBill wholeResource calibration (Classical.choose (havail i)) ≤
    protocolBill wholeResource calibration G
  rw [h1]
  exact an_admissible_protocol_bills_at_least_what_the_family_needs wholeResource calibration
    maintained sufficient usesToRealize keptP fam hbill hmaint hsuff G (famOf i) hG.1

/-- B07b's declared form fails at the protocol binding wherever two different admissible protocols
keep exactly what the family needs. -/
theorem at_the_protocol_binding_two_protocols_that_keep_the_same_break_the_unique_minimum
    (hbill : ∀ p, (calibration (wholeResource p) : ℝ) = ((keptP p).card : ℝ))
    (hmaint : ∀ p, maintained p = (↑(keptP p) : Set Record))
    (hsuff : ∀ p sigma d, sufficient p sigma d → (↑(fam d) : Set Record) ⊆ sigma)
    (i : ι) (p q : P)
    (hp : keptP p = (famOf i).biUnion fam ∧
      protocolAdmissible wholeResource calibration maintained sufficient usesToRealize C
        (famOf i) p)
    (hq : keptP q = (famOf i).biUnion fam ∧
      protocolAdmissible wholeResource calibration maintained sufficient usesToRealize C
        (famOf i) q)
    (hne : p ≠ q) :
    ¬ APFB07b.BWUniqueMinimum (Interface := ι) (Configuration := fun _ => P)
      (fun i p => protocolAdmissible wholeResource calibration maintained sufficient
        usesToRealize C (famOf i) p)
      (fun _ p => protocolBill wholeResource calibration p) := by
  intro h
  obtain ⟨G, _, huniq⟩ := h i
  have hmin : ∀ r : P, keptP r = (famOf i).biUnion fam →
      protocolAdmissible wholeResource calibration maintained sufficient usesToRealize C
        (famOf i) r →
      APFB07b.IsMinimum
        (fun p => protocolAdmissible wholeResource calibration maintained sufficient
          usesToRealize C (famOf i) p)
        (fun p => protocolBill wholeResource calibration p) r := by
    intro r hr hadm
    refine ⟨hadm, fun H hH => ?_⟩
    have h1 : protocolBill wholeResource calibration r =
        ((((famOf i).biUnion fam).card : ℕ) : ℝ) := by
      show (calibration (wholeResource r) : ℝ) = _
      rw [hbill, hr]
    show protocolBill wholeResource calibration r ≤ protocolBill wholeResource calibration H
    rw [h1]
    exact an_admissible_protocol_bills_at_least_what_the_family_needs wholeResource calibration
      maintained sufficient usesToRealize keptP fam hbill hmaint hsuff H (famOf i) hH.1
  exact hne ((huniq p (hmin p hp.1 hp.2)).trans (huniq q (hmin q hq.1 hq.2)).symm)

/-- B07b's declared form, with no guard, where a configuration is the set of records an admissible
protocol keeps and its cost the number of them: the records the family needs are the one minimum. -/
theorem on_what_is_kept_the_minimum_is_unique
    (hmaint : ∀ p, maintained p = (↑(keptP p) : Set Record))
    (hsuff : ∀ p sigma d, sufficient p sigma d → (↑(fam d) : Set Record) ⊆ sigma)
    (havail : ∀ i, ∃ p, keptP p = (famOf i).biUnion fam ∧
      protocolAdmissible wholeResource calibration maintained sufficient usesToRealize C
        (famOf i) p) :
    APFB07b.BWUniqueMinimum (Interface := ι) (Configuration := fun _ => Finset Record)
      (fun i K => ∃ p, keptP p = K ∧
        protocolAdmissible wholeResource calibration maintained sufficient usesToRealize C
          (famOf i) p)
      (fun _ K => ((K.card : ℕ) : ℝ)) := by
  intro i
  obtain ⟨p, hk, hadm⟩ := havail i
  refine ⟨(famOf i).biUnion fam, ⟨⟨p, hk, hadm⟩, fun K hK => ?_⟩, fun K hK => ?_⟩
  · obtain ⟨q, hq, hqadm⟩ := hK
    have hsub := a_server_keeps_what_its_family_needs maintained sufficient usesToRealize keptP
      fam hmaint hsuff q (famOf i) hqadm.1
    rw [hq] at hsub
    exact Nat.cast_le.mpr (Finset.card_le_card hsub)
  · obtain ⟨⟨q, hq, hqadm⟩, hmin⟩ := hK
    have hsub := a_server_keeps_what_its_family_needs maintained sufficient usesToRealize keptP
      fam hmaint hsuff q (famOf i) hqadm.1
    rw [hq] at hsub
    have hle : ((K.card : ℕ) : ℝ) ≤ ((((famOf i).biUnion fam).card : ℕ) : ℝ) :=
      hmin ((famOf i).biUnion fam) ⟨p, hk, hadm⟩
    exact (Finset.eq_of_subset_of_card_le hsub (Nat.cast_le.mp hle)).symm

/-- B07a's declared form at the same binding: the records the family needs are selected. -/
theorem on_what_is_kept_what_the_family_needs_is_selected
    (hmaint : ∀ p, maintained p = (↑(keptP p) : Set Record))
    (hsuff : ∀ p sigma d, sufficient p sigma d → (↑(fam d) : Set Record) ⊆ sigma)
    (havail : ∀ i, ∃ p, keptP p = (famOf i).biUnion fam ∧
      protocolAdmissible wholeResource calibration maintained sufficient usesToRealize C
        (famOf i) p) :
    A2Selection (Interface := ι) (Configuration := fun _ => Finset Record)
      (fun i K => ∃ p, keptP p = K ∧
        protocolAdmissible wholeResource calibration maintained sufficient usesToRealize C
          (famOf i) p)
      (fun _ K => ((K.card : ℕ) : ℝ)) (fun i => (famOf i).biUnion fam) := by
  intro i
  obtain ⟨p, hk, hadm⟩ := havail i
  refine ⟨⟨p, hk, hadm⟩, fun K hK => ?_⟩
  obtain ⟨q, hq, hqadm⟩ := hK
  have hsub := a_server_keeps_what_its_family_needs maintained sufficient usesToRealize keptP
    fam hmaint hsuff q (famOf i) hqadm.1
  rw [hq] at hsub
  exact Nat.cast_le.mpr (Finset.card_le_card hsub)

end

end APFB07a
