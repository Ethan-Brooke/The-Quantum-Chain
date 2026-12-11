/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-02;
 not gated, not reviewed, not released, not a live node)
name: APFB06_the_proposed_reduced_B06_gives_the_record_bill_and_the_bill_alone_gives_the_marginal_floor
title: The proposed form of the reduced B06, with its bill said of processes, gives the spine's record bill; the record bill alone gives B05's marginal floor and the zero bill, with no use of the occupancy clause of 14 September
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The spine's definition APFB06.RecordBill (Def_APFB06_RecordBill, node of
 2026-12-01, from FOUNDATION_SOURCES_2026-12-02_136, sha256 of the definition as in its manifest) and
 its theorem APFB06.marginalFloor_of_recordBill (accepted proof in the same source set), whose proof
 opens its B06 hypothesis only at its second part, the record bill (read here, and by Sib's receipt of
 16:58). This ledger's Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes, the proposed form of the
 reduced B06 with sentence 7 said of every process (author's word of 2026-11-20 09:29 HST, "Say process,
 keep going on this work"). The builder's fix-it plan, version 2, task T5 and question 2.
status: DRAFT. Built in a check root that holds the spine's sources beside the ledger's closure of the
 proposed form; not yet in a single library tree (fix-it plan T9). The proposed form is PROPOSED, NOT A
 DECLARED FORM; nothing here makes it one.
statement: (1) recordBill_of_proposed_bill_on_processes: the proposed form gives RecordBill on the same
 resource, calibration, kept fragments and epsilon. (2) marginalFloor_of_recordBill_alone: RecordBill
 alone gives APFB05.MarginalFloor on the same data and capacity as the spine's
 marginalFloor_of_recordBill, with no occupancy hypothesis; the proof is the spine's, with its one use of
 the B06 hypothesis replaced by the record bill. (3) marginalFloor_of_proposed_bill_on_processes: so the
 proposed reduced B06 gives that marginal floor. (4) zero_bill_of_recordBill_alone: RecordBill alone
 gives the zero bill of a word whose fragments keep no record.
note: This narrows question 2 of the fix-it plan for B05 and the zero bill: on these two the spine's
 results do not need the amendment of 14 September, only sentence 7, and the proposed reduced form
 supplies sentence 7. It says nothing of B03, whose spine theorem also takes the record-service
 clauses, nor of whether the proposed form is to be installed. That is the author's.
-/
import Definitions.Def_APFB06_RecordBill
import Definitions.Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes
import Definitions.Def_APF_B05_DeclaredInput_r2
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open APFPaper1.Continuation APFPaper1.Source APFB06

namespace APFB06.ReducedBill

/-- The proposed form of the reduced B06 gives the spine's record bill. -/
theorem recordBill_of_proposed_bill_on_processes
    {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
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
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) :
    RecordBill resource calibration keptFrag epsilon := by
  intro g
  obtain ⟨-, hall, -⟩ := h
  obtain ⟨-, -, heps, hbill, -⟩ := hall g
  exact ⟨heps, hbill⟩

/-- The record bill alone gives B05's marginal floor, on the data of the spine's
`marginalFloor_of_recordBill`, with no occupancy hypothesis. -/
theorem marginalFloor_of_recordBill_alone
    {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
    [∀ g, DecidableEq (Record g)]
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
    (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
    [∀ g, DecidableEq (Task (Cont step resource calibration C g) (D g))]
    (protocols : (g : Context) → Set (WordFrom Frag g))
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      Task (Cont step resource calibration C g) (D g) → Prop)
    (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
      Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
    (epsilon : Context → ℝ)
    (hbillAll : RecordBill resource calibration keptFrag epsilon) :
    APFB05.MarginalFloor (fun g (p : {p // p ∈ protocols g}) => resource g p.val)
      calibration
      (fun g (p : {p // p ∈ protocols g}) => (↑(keptByFragments keptFrag g p.val.2) : Set (Record g)))
      sufficient usesToRealize (fun _ _ => True) (fun g => (C g : ℝ)) epsilon := by
  intro g
  obtain ⟨heps, hbill⟩ := hbillAll g
  refine ⟨heps, ?_⟩
  intro S d _ hS hT hnov
  let kept (p : {w // w ∈ protocols g}) := keptByFragments keptFrag g p.val.2
  let maintained (p : {w // w ∈ protocols g}) := (↑(kept p) : Set (Record g))
  let whole (p : {w // w ∈ protocols g}) := resource g p.val
  let cost := familyCost whole (calibration g) maintained (sufficient g) (usesToRealize g)
  let serves (p : {w // w ∈ protocols g})
      (F : Finset (Task (Cont step resource calibration C g) (D g))) :=
    ∀ e ∈ F, ∃ u : Set (Record g),
      u ⊆ maintained p ∧ sufficient g p u e ∧ usesToRealize g p e u
  have least (F) (hF : familyFeasible maintained (sufficient g) (usesToRealize g) F) :
      ∃ p, serves p F ∧ (∀ q, serves q F → (kept p).card ≤ (kept q).card) ∧
        cost F = epsilon g * ((kept p).card : ℝ) := by
    classical
    have hex : ∃ n : ℕ, ∃ p, serves p F ∧ (kept p).card = n := by
      obtain ⟨p, hp⟩ := hF
      exact ⟨_, p, hp, rfl⟩
    obtain ⟨p, hp, hpn⟩ := Nat.find_spec hex
    have hmin (q) (hq : serves q F) : (kept p).card ≤ (kept q).card := by
      rw [hpn]
      exact Nat.find_min' hex ⟨q, hq, rfl⟩
    refine ⟨p, hp, hmin, ?_⟩
    unfold cost familyCost
    apply IsLeast.csInf_eq
    refine ⟨⟨p, hp, hbill p.val⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    change _ ≤ (calibration g (resource g q.val) : ℝ)
    rw [hbill q.val]
    apply mul_le_mul_of_nonneg_left _ heps.le
    exact_mod_cast hmin q hq
  obtain ⟨p, hp, hmin, hcostS⟩ := least S hS.1
  obtain ⟨q, hq, _, hcostT⟩ := least (insert d S) hT.1
  have hqS : serves q S := fun e he => hq e (Finset.mem_insert_of_mem he)
  have hlt : (kept p).card < (kept q).card := by
    apply Nat.lt_of_le_of_ne (hmin q hqS)
    intro heq
    obtain ⟨eta, heta, hnovel⟩ := hnov
    apply hnovel q hqS
    · change (calibration g (resource g q.val) : ℝ) ≤ cost S + eta
      rw [hcostS, hbill q.val]
      change epsilon g * ((kept q).card : ℝ) ≤ epsilon g * ((kept p).card : ℝ) + eta
      rw [heq]
      linarith
    · obtain ⟨u, hsub, hsuff, _⟩ := hq d (Finset.mem_insert_self d S)
      exact ⟨u, hsub, hsuff⟩
  have hcount : ((kept p).card : ℝ) + 1 ≤ ((kept q).card : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  have hprice := mul_le_mul_of_nonneg_left hcount heps.le
  change epsilon g ≤ cost (insert d S) - cost S
  rw [hcostS, hcostT]
  linarith [mul_add (epsilon g) ((kept p).card : ℝ) 1]

/-- So the proposed form of the reduced B06 gives that marginal floor. -/
theorem marginalFloor_of_proposed_bill_on_processes
    {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
    [∀ g, DecidableEq (Record g)]
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
    (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
    [∀ g, DecidableEq (Task (Cont step resource calibration C g) (D g))]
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
    (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J
      actualJoint keptFrag sufficient usesToRealize tested epsilon) :
    APFB05.MarginalFloor (fun g (p : {p // p ∈ protocols g}) => resource g p.val)
      calibration
      (fun g (p : {p // p ∈ protocols g}) => (↑(keptByFragments keptFrag g p.val.2) : Set (Record g)))
      sufficient usesToRealize (fun _ _ => True) (fun g => (C g : ℝ)) epsilon :=
  marginalFloor_of_recordBill_alone step resource calibration C D protocols keptFrag sufficient
    usesToRealize epsilon
    (recordBill_of_proposed_bill_on_processes step resource calibration C D protocols J actualJoint
      keptFrag sufficient usesToRealize tested epsilon h)

/-- The record bill alone gives the zero bill of a word whose fragments keep no record. -/
theorem zero_bill_of_recordBill_alone
    {Context : Type*} {Frag : Context → Context → Type*} {R Record : Context → Type*}
    [∀ g, DecidableEq (Record g)]
    (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal)
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (epsilon : Context → ℝ)
    (hbillAll : RecordBill resource calibration keptFrag epsilon)
    (g : Context) (w : WordFrom Frag g) (empty : keptByFragments keptFrag g w.2 = ∅) :
    (calibration g (resource g w) : ℝ) = 0 := by
  rw [(hbillAll g).2 w, empty]
  simp

end APFB06.ReducedBill
