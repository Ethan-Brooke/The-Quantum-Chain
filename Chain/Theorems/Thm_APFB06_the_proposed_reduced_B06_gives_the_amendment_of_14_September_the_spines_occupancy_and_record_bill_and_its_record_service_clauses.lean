/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-02;
 not gated, not reviewed, not released, not a live node)
name: APFB06_the_proposed_reduced_B06_gives_the_amendment_of_14_September_the_spines_occupancy_and_record_bill_and_its_record_service_clauses
title: The proposed form of the reduced B06, with its bill said of processes, gives B06 as amended on 14 September on the words of the world, the spine's OccupancyAndRecordBill, its RecordServiceAndBill and its OccupantScoreClauses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. This ledger's Def_APF_B06_DeclaredInput (AmendedB06_20260914) and
 Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes (AmendedB06_proposed_bill_on_processes); the
 spine's definitions APFB06.OccupancyAndRecordBill (Def_APFB06_RecordBill) and
 APFB06.RecordServiceAndBill (Def_APFB06_RecordServiceAndBill) and APFB06.OccupantScoreClauses
 (Def_APFB06_OccupantScoreClauses), byte-exact from
 FOUNDATION_SOURCES_2026-12-02_136; this ledger's APFPaper1.Source.OneRecordEach and DrawsExactly. Asked by
 Sib's MSG_sib_006 and her tee-up of 18:53, section 4: "does the reduced form give the amendment of 14
 September? A theorem ends the question."
status: DRAFT. Built beside the spine's two definitions; not yet in a single library tree. The proposed
 form is PROPOSED, NOT A DECLARED FORM; nothing here makes it one.
statement: On the same words, resource, calibration, capacity, domain, protocols, joint class, actual
 joint, kept fragments, sufficiency, use, tested distinctions and epsilon:
 (1) amended_20260914_of_proposed_bill_on_processes: the proposed form gives AmendedB06_20260914 with
 Cont := the continuation of the words and the whole resource of a protocol its word's resource.
 (2) occupancyAndRecordBill_of_proposed_bill_on_processes: it gives the spine's OccupancyAndRecordBill.
 (3) recordServiceAndBill_of_proposed_bill_on_processes: it gives the spine's RecordServiceAndBill.
 (4) occupantScoreClauses_of_proposed_bill_on_processes: it gives the spine's OccupantScoreClauses.
note: The first conjunct of the proposed form is the amendment of 14 September on the words of the world,
 with two clauses more (the occupant's protocol draws exactly the carried family, and every part of it
 can be drawn alone). Its sentence 7 is RecordBill. Its OneRecordEach is RecordServiceAndBill's record for
 each distinction, and its protocol that draws exactly the empty family draws no tested distinction. So
 every spine member that assumes the amendment of 14 September on these words, OccupancyAndRecordBill,
 RecordServiceAndBill or OccupantScoreClauses holds under the proposed reduced form. Whether the proposed form is to be
 installed is the author's.
-/
import Definitions.Def_APFB06_RecordServiceAndBill
import Definitions.Def_APFB06_OccupantScoreClauses
import Definitions.Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes

set_option autoImplicit false

open APFPaper1.Continuation APFPaper1.Source APFB06

namespace APFB06.ReducedGives

section
variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
  [∀ g, DecidableEq (Record g)]
  (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
  (resource : (g : Context) → WordFrom Frag g → R g)
  (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
  (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
  (protocols : (g : Context) → Set (WordFrom Frag g))
  (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) →
    Set {p // p ∈ protocols g})
  (actualJoint :
    Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
  (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
  (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
    Task (Cont step resource calibration C g) (D g) → Prop)
  (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
    Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
  (tested : (g : Context) → Task (Cont step resource calibration C g) (D g) → Prop)
  (epsilon : Context → ℝ)

/-- The proposed reduced B06 gives B06 as amended on 14 September, on the words of the world. -/
theorem amended_20260914_of_proposed_bill_on_processes
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) :
    AmendedB06_20260914 (Cont step resource calibration C) D protocols J
      (fun g p => resource g p.val) calibration C actualJoint := by
  obtain ⟨⟨o, ho, hne, hcost, p, hp, hx, -, -⟩, -, -⟩ := h
  exact ⟨o, ho, hne, hcost, p, hp, hx⟩

/-- The proposed reduced B06 gives the spine's typing of B06 as occupancy with the record bill. -/
theorem occupancyAndRecordBill_of_proposed_bill_on_processes
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) :
    OccupancyAndRecordBill step resource calibration C D protocols J actualJoint keptFrag epsilon := by
  refine ⟨amended_20260914_of_proposed_bill_on_processes step resource calibration C D protocols J
    actualJoint keptFrag sufficient usesToRealize tested epsilon h, ?_⟩
  intro g
  obtain ⟨-, hall, -⟩ := h
  obtain ⟨-, -, heps, hbill, -⟩ := hall g
  exact ⟨heps, hbill⟩

/-- The proposed reduced B06 gives the spine's record-service clauses with the bill. -/
theorem recordServiceAndBill_of_proposed_bill_on_processes
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) :
    RecordServiceAndBill step resource calibration C D protocols J actualJoint keptFrag sufficient
      usesToRealize tested epsilon := by
  refine ⟨occupancyAndRecordBill_of_proposed_bill_on_processes step resource calibration C D protocols
    J actualJoint keptFrag sufficient usesToRealize tested epsilon h, ?_⟩
  intro g
  obtain ⟨-, hall, -⟩ := h
  obtain ⟨hone, -, -, -, q0, -, hq0⟩ := hall g
  refine ⟨hone, q0, ?_⟩
  intro d hd hdraw
  exact absurd (hq0 d hd hdraw) (Finset.notMem_empty d)

/-- The proposed reduced B06 gives the spine's occupant-score clauses. -/
theorem occupantScoreClauses_of_proposed_bill_on_processes
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) :
    OccupantScoreClauses step resource calibration C D protocols J actualJoint keptFrag sufficient
      usesToRealize tested epsilon := by
  have hbill := (occupancyAndRecordBill_of_proposed_bill_on_processes step resource calibration C D
    protocols J actualJoint keptFrag sufficient usesToRealize tested epsilon h).2
  obtain ⟨⟨o, ho, hne, hcost, p, hp, hx, hex, hparts⟩, hall, -⟩ := h
  refine ⟨⟨o, ho, hne, hcost, p, hp, hx, hex, hparts⟩, fun g => ?_, hbill⟩
  obtain ⟨hone, hevery, -, -, -⟩ := hall g
  exact ⟨hone, hevery⟩

end

end APFB06.ReducedGives
