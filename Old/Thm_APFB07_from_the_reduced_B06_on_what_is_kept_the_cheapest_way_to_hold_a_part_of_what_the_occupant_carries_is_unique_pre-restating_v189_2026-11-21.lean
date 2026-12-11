/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFB07_from_the_reduced_B06_on_what_is_kept_the_cheapest_way_to_hold_a_part_of_what_the_occupant_carries_is_unique
title: From this seat's proposed form of the reduced B06 with the bill said of every process: with a configuration what is kept, and the interfaces the parts of what the occupant carries, B07b's declared form holds with no guard, B07a's holds, and what the occupant's own protocol keeps is the selected configuration for the whole family
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author's word of 2026-11-20 10:42 HST, "Yes", to this seat's question "Is
 a configuration what is kept?" (this seat's record
 RULING_a_configuration_is_what_is_kept_2026-11-20). This seat's
 Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes (pass 97): its Lean re-read in this pass,
 with the definitions of Cont (Def_APFPaper1_ContinuationWords) and of OriginalAlignment and
 originalCost (Def_APF_B06_DeclaredInput). The
 pull-back seat's note on its proposed revision 2026-11-20.2 and its ruling record of 2026-11-20
 10:22 HST, read in full from the project: in that proposal B07a and B07b stay as inputs.
status: PROVED from the PROPOSED form, which is this seat's typing of the reduced B06 and is not a
 declared form: the reduced B06 is in no installed revision, and ten typing choices in the form are
 open to the author. Of the form this proof uses the occupant part (sentences 1 to 4 and 9), that
 every record kept is the record of something drawn (sentence 6) and the bill (sentence 7). It does
 not use sentences 5, 8, 10 or 11. No declared input is consumed.
consumes_inputs: none in a declared form.
statement:
 - (from_the_reduced_B06_a_part_of_what_the_occupant_carries_is_drawn_exactly_at_a_bill_the_capacity_allows)
 - (from_the_reduced_B06_on_what_is_kept_the_cheapest_way_to_hold_a_part_of_what_the_occupant_carries_is_unique)
   there is an occupant of the actual joint, with a protocol of its own that draws exactly what it
   carries, such that, with the interfaces the parts of what it carries and a configuration the set
   of records kept by a protocol that serves the part at a bill the capacity allows, and the cost
   of a configuration epsilon for each record in it:
   B07b's declared form holds; and B07a's declared form holds of a selection whose value at the
   whole family is what the occupant's protocol keeps.
not claimed: anything about a family that is not a part of what the occupant carries; that this
 binding is the source's beyond the author's word above; that the rivals in the source's minimum are
 the ways of meeting one task (Paper 0's account, not ruled); that B07b or B07a retires. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes
import Theorems.Thm_APFB07_on_what_is_kept_what_a_protocol_that_draws_exactly_a_family_keeps_is_the_one_cheapest_configuration

set_option autoImplicit false

namespace APFB06
open APFPaper1.Continuation

section

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
variable [∀ g, DecidableEq (Record g)]
variable (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
variable (resource : (g : Context) → WordFrom Frag g → R g)
variable (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
variable (D : (g : Context) →
  Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
variable (protocols : (g : Context) → Set (WordFrom Frag g))
variable (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) →
  Set {p // p ∈ protocols g})
variable (actualJoint :
  Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
variable (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
variable (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
  Task (Cont step resource calibration C g) (D g) → Prop)
variable (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
  Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
variable (tested : (g : Context) → Task (Cont step resource calibration C g) (D g) → Prop)
variable (epsilon : Context → ℝ)

/-- From the form: there is an occupant of the actual joint, with a protocol of its own that draws
exactly what it carries, every part of whose family is drawn exactly by a protocol whose bill
the capacity allows. -/
theorem from_the_reduced_B06_a_part_of_what_the_occupant_carries_is_drawn_exactly_at_a_bill_the_capacity_allows
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) :
    ∃ o : Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g),
      o ∈ actualJoint ∧ o.2.carried.Nonempty ∧
      ∃ p0 : {p // p ∈ protocols o.1}, p0 ∈ J o.1 o.2.carried ∧
        APFPaper1.Source.DrawsExactly
          (fun q : {p // p ∈ protocols o.1} =>
            (↑(keptByFragments keptFrag o.1 q.val.2) : Set (Record o.1)))
          (sufficient o.1) (usesToRealize o.1) (tested o.1) p0 o.2.carried ∧
        ∀ S : {S : Finset (Task (Cont step resource calibration C o.1) (D o.1)) //
            S ⊆ o.2.carried},
          ∃ q : {p // p ∈ protocols o.1},
            APFPaper1.Source.DrawsExactly
              (fun q : {p // p ∈ protocols o.1} =>
                (↑(keptByFragments keptFrag o.1 q.val.2) : Set (Record o.1)))
              (sufficient o.1) (usesToRealize o.1) (tested o.1) q S.val ∧
            APFB07a.protocolBill (fun p : {p // p ∈ protocols o.1} => resource o.1 p.val)
              (calibration o.1) q ≤ ((C o.1 : NNReal) : ℝ) := by
  obtain ⟨⟨o, ho, hne, _, p0, hp0J, ⟨x, hx⟩, hp0, hparts⟩, hall, _⟩ := h
  obtain ⟨_, h6, heps, hbill, _⟩ := hall o.1
  refine ⟨o, ho, hne, p0, hp0J, hp0, fun S => ?_⟩
  obtain ⟨q, hq⟩ := hparts S.val S.property
  have hp0S : APFB07a.Serves
      (fun q : {p // p ∈ protocols o.1} =>
        (↑(keptByFragments keptFrag o.1 q.val.2) : Set (Record o.1)))
      (sufficient o.1) (usesToRealize o.1) S.val p0 :=
    fun d hd => hp0.1 d (S.property hd)
  have hsub := APFB07a.a_protocol_that_draws_exactly_a_family_keeps_nothing_a_server_of_it_does_not
    (sufficient o.1) (usesToRealize o.1) (tested o.1)
    (fun q : {p // p ∈ protocols o.1} => keptByFragments keptFrag o.1 q.val.2) h6 q S.val hq p0
    hp0S
  refine ⟨q, hq, ?_⟩
  show (calibration o.1 (resource o.1 q.val) : ℝ) ≤ ((C o.1 : NNReal) : ℝ)
  have h1 : (calibration o.1 (resource o.1 q.val) : ℝ) ≤
      (calibration o.1 (resource o.1 p0.val) : ℝ) := by
    rw [hbill q.val, hbill p0.val]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hsub)) heps.le
  exact le_trans h1 (NNReal.coe_le_coe.mpr hx.2)

/-- From the form, with a configuration what is kept and the interfaces the parts of what the
occupant carries: B07b's declared form holds with no guard, and B07a's holds of a selection whose
value at the whole family is what the occupant's own protocol keeps. -/
theorem from_the_reduced_B06_on_what_is_kept_the_cheapest_way_to_hold_a_part_of_what_the_occupant_carries_is_unique
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) :
    ∃ o : Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g),
      o ∈ actualJoint ∧ o.2.carried.Nonempty ∧
      ∃ p0 : {p // p ∈ protocols o.1}, p0 ∈ J o.1 o.2.carried ∧
        APFPaper1.Source.DrawsExactly
          (fun q : {p // p ∈ protocols o.1} =>
            (↑(keptByFragments keptFrag o.1 q.val.2) : Set (Record o.1)))
          (sufficient o.1) (usesToRealize o.1) (tested o.1) p0 o.2.carried ∧
        APFB07b.BWUniqueMinimum
          (Interface := {S : Finset (Task (Cont step resource calibration C o.1) (D o.1)) //
            S ⊆ o.2.carried})
          (Configuration := fun _ => Finset (Record o.1))
          (fun S K => ∃ p : {p // p ∈ protocols o.1},
            keptByFragments keptFrag o.1 p.val.2 = K ∧
            APFB07a.protocolAdmissible
              (fun p : {p // p ∈ protocols o.1} => resource o.1 p.val) (calibration o.1)
              (fun q : {p // p ∈ protocols o.1} =>
                (↑(keptByFragments keptFrag o.1 q.val.2) : Set (Record o.1)))
              (sufficient o.1) (usesToRealize o.1) ((C o.1 : NNReal) : ℝ) S.val p)
          (fun _ K => epsilon o.1 * ((K.card : ℕ) : ℝ)) ∧
        ∃ realized : {S : Finset (Task (Cont step resource calibration C o.1) (D o.1)) //
            S ⊆ o.2.carried} → Finset (Record o.1),
          realized ⟨o.2.carried, Finset.Subset.refl _⟩ =
            keptByFragments keptFrag o.1 p0.val.2 ∧
          APFB07a.A2Selection
            (Interface := {S : Finset (Task (Cont step resource calibration C o.1) (D o.1)) //
              S ⊆ o.2.carried})
            (Configuration := fun _ => Finset (Record o.1))
            (fun S K => ∃ p : {p // p ∈ protocols o.1},
              keptByFragments keptFrag o.1 p.val.2 = K ∧
              APFB07a.protocolAdmissible
                (fun p : {p // p ∈ protocols o.1} => resource o.1 p.val) (calibration o.1)
                (fun q : {p // p ∈ protocols o.1} =>
                  (↑(keptByFragments keptFrag o.1 q.val.2) : Set (Record o.1)))
                (sufficient o.1) (usesToRealize o.1) ((C o.1 : NNReal) : ℝ) S.val p)
            (fun _ K => epsilon o.1 * ((K.card : ℕ) : ℝ)) realized := by
  obtain ⟨o, ho, hne, p0, hp0J, hp0, havail⟩ :=
    from_the_reduced_B06_a_part_of_what_the_occupant_carries_is_drawn_exactly_at_a_bill_the_capacity_allows
      step resource calibration C D protocols J actualJoint keptFrag sufficient usesToRealize
      tested epsilon h
  obtain ⟨_, hall, _⟩ := h
  obtain ⟨_, h6, heps, _, _⟩ := hall o.1
  refine ⟨o, ho, hne, p0, hp0J, hp0, ?_, ?_⟩
  · exact APFB07a.on_what_is_kept_the_minimum_is_unique_where_each_family_is_drawn_exactly_at_a_bill_the_capacity_allows
      (fun p : {p // p ∈ protocols o.1} => resource o.1 p.val) (calibration o.1) (sufficient o.1)
      (usesToRealize o.1) (tested o.1)
      (fun q : {p // p ∈ protocols o.1} => keptByFragments keptFrag o.1 q.val.2) (epsilon o.1)
      ((C o.1 : NNReal) : ℝ)
      (fun S : {S : Finset (Task (Cont step resource calibration C o.1) (D o.1)) //
        S ⊆ o.2.carried} => S.val) heps h6 havail
  · obtain ⟨realized, hre, hsel⟩ :=
      APFB07a.on_what_is_kept_what_is_kept_to_draw_exactly_each_family_is_selected
        (fun p : {p // p ∈ protocols o.1} => resource o.1 p.val) (calibration o.1)
        (sufficient o.1) (usesToRealize o.1) (tested o.1)
        (fun q : {p // p ∈ protocols o.1} => keptByFragments keptFrag o.1 q.val.2) (epsilon o.1)
        ((C o.1 : NNReal) : ℝ)
        (fun S : {S : Finset (Task (Cont step resource calibration C o.1) (D o.1)) //
          S ⊆ o.2.carried} => S.val) heps h6 havail
    obtain ⟨q, hq, hqk⟩ := hre ⟨o.2.carried, Finset.Subset.refl _⟩
    refine ⟨realized, ?_, hsel⟩
    rw [← hqk]
    exact APFB07a.two_protocols_that_draw_exactly_the_same_family_keep_the_same_records
      (sufficient o.1) (usesToRealize o.1) (tested o.1)
      (fun q : {p // p ∈ protocols o.1} => keptByFragments keptFrag o.1 q.val.2) h6 q p0
      o.2.carried hq hp0

end

end APFB06
