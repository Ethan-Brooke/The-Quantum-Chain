/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-03; not gated, not reviewed,
 not released)
name: APFB05_the_marginal_floor_sees_a_protocols_resource_only_through_its_bill_so_it_carries_to_a_record_ledger_with_the_same_bills_and_K1s_ledger_party_score_takes_it
title: B05's marginal floor sees a protocol's whole resource and calibration only through its bill, so it carries to any data with the same bills; on a record ledger whose records each cost epsilon and whose kept records are the ones the data bill, the floor holds at each context, and K1's ledger party score takes it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. APFB05.MarginalFloor (Def_APF_B05_DeclaredInput_r2) and the family cost, feasibility,
 admissibility and support novelty it is written in (Def_APFPaper1_FamilyCost). The record ledger, its whole
 resource, calibration and maintained records (Def_APFPaper1_RecordLedger). LedgerAvailable and LedgerCounted
 (Def_APFPaper5_K1_LedgerScore) and ledger_counted_family_party_score_satisfies_K1
 (Thm_APFPaper5_K1_ledger_party_score). The builder's note on T5 group D of 2026-12-02 18:43, section 3: the
 one open join, and the congruence it names. Work-list item P-4 in Sib's plan, version 3.
status: Every statement is about SUPPLIED data. Nothing here says the data are the source's original tasks,
 protocols and bills, and nothing here is a declared form. The floor is a hypothesis throughout.
statement: in words.
 1. The family cost, admissibility and support novelty of two sets of data are the same where the data share
    what is maintained, sufficient and used, and every protocol has the same bill in both.
 2. So B05's marginal floor holds for the one exactly when it holds for the other.
 3. On a record ledger whose records all cost c, a protocol's bill is c times the number of records it keeps.
 4. Take data whose maintained records are a finite kept set, whose bills are epsilon times the number kept, and
    on which the floor holds. At any one context, the record ledger with every record costing epsilon, those
    kept sets, and that context's sufficiency and use has the floor, said at that one context.
 5. On that ledger, a family is counted exactly when it is counted on the original data at that context.
 6. So K1's two typed conditions hold for the ledger party score of a counted family, wherever the ledger
    serves exactly (LedgerAvailable), from the floor on the original data.
note: Statement 6 closes the one join that T5 group D left open, as a theorem for any data with such bills. The
 check file beside the tree puts the spine's record bill and marginalFloor_of_recordBill_alone into it. The
 availability hypothesis stays a hypothesis: it is the author's call 4 of 2026-11-14 and is not installed. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APF_B05_DeclaredInput_r2
import Theorems.Thm_APFPaper5_K1_ledger_party_score

set_option autoImplicit false

open APFPaper1 APFPaper1.Source

namespace APFB05.BillCongr

section OneContext

variable {D P R R' Record : Type*}
  (wr : P → R) (cal : R → NNReal) (wr' : P → R') (cal' : R' → NNReal)
  (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
  (usesToRealize : P → D → Set Record → Prop)

/-- 1a. Two sets of data with the same bills have the same family cost. -/
theorem familyCost_congr (h : ∀ p, cal (wr p) = cal' (wr' p)) (S : Finset D) :
    familyCost wr cal maintained sufficient usesToRealize S =
      familyCost wr' cal' maintained sufficient usesToRealize S := by
  unfold familyCost
  simp only [h]

/-- 1b. Two sets of data with the same bills have the same admissible families. -/
theorem familyAdmissible_congr (h : ∀ p, cal (wr p) = cal' (wr' p)) (C : ℝ) (S : Finset D) :
    familyAdmissible wr cal maintained sufficient usesToRealize C S ↔
      familyAdmissible wr' cal' maintained sufficient usesToRealize C S := by
  unfold familyAdmissible
  rw [familyCost_congr wr cal wr' cal' maintained sufficient usesToRealize h S]

/-- 1c. Two sets of data with the same bills have the same support-novel additions. -/
theorem supportNovel_congr (h : ∀ p, cal (wr p) = cal' (wr' p)) (S : Finset D) (d : D) :
    supportNovel wr cal maintained sufficient usesToRealize S d ↔
      supportNovel wr' cal' maintained sufficient usesToRealize S d := by
  unfold supportNovel
  simp only [h, familyCost_congr wr cal wr' cal' maintained sufficient usesToRealize h S]

end OneContext

/-- 2. B05's marginal floor holds on one set of data exactly when it holds on another with the same bills. -/
theorem marginalFloor_congr {Context : Type*} {D P R R' Record : Context → Type*}
    [∀ g, DecidableEq (D g)]
    (wr : (g : Context) → P g → R g) (cal : (g : Context) → R g → NNReal)
    (wr' : (g : Context) → P g → R' g) (cal' : (g : Context) → R' g → NNReal)
    (maintained : (g : Context) → P g → Set (Record g))
    (sufficient : (g : Context) → P g → Set (Record g) → D g → Prop)
    (usesToRealize : (g : Context) → P g → D g → Set (Record g) → Prop)
    (tested : (g : Context) → D g → Prop) (C epsilon : Context → ℝ)
    (h : ∀ g p, cal g (wr g p) = cal' g (wr' g p)) :
    MarginalFloor wr cal maintained sufficient usesToRealize tested C epsilon ↔
      MarginalFloor wr' cal' maintained sufficient usesToRealize tested C epsilon := by
  unfold MarginalFloor
  refine forall_congr' fun g => ?_
  simp only [familyAdmissible_congr (wr g) (cal g) (wr' g) (cal' g) (maintained g) (sufficient g)
      (usesToRealize g) (h g),
    supportNovel_congr (wr g) (cal g) (wr' g) (cal' g) (maintained g) (sufficient g)
      (usesToRealize g) (h g),
    familyCost_congr (wr g) (cal g) (wr' g) (cal' g) (maintained g) (sufficient g)
      (usesToRealize g) (h g)]

/-- 3. On a record ledger whose records all cost c, a protocol's bill is c times the number kept. -/
theorem ledger_bill_of_constant_cost {D P Record : Type*} (L : RecordLedger D P Record) (c : NNReal)
    (hc : ∀ a, L.cost a = c) (p : P) :
    ((L.calibration (L.wholeResource p) : NNReal) : ℝ) = (c : ℝ) * ((L.kept p).card : ℝ) := by
  rw [L.bill_eq_sum p]
  simp only [hc, Finset.sum_const, nsmul_eq_mul]
  ring

/-- 4. The floor carried to a record ledger at one context. The ledger's records each cost epsilon at
that context, it keeps what the data keep, and its sufficiency and use are the data's there. -/
theorem ledger_floor_at_of_floor_on_the_same_bills {Context : Type*} {D P R Record : Context → Type*}
    [∀ g, DecidableEq (D g)]
    (wr : (g : Context) → P g → R g) (cal : (g : Context) → R g → NNReal)
    (kept : (g : Context) → P g → Finset (Record g))
    (sufficient : (g : Context) → P g → Set (Record g) → D g → Prop)
    (usesToRealize : (g : Context) → P g → D g → Set (Record g) → Prop)
    (tested : (g : Context) → D g → Prop) (C epsilon : Context → ℝ)
    (hfloor : MarginalFloor wr cal (fun g p => (↑(kept g p) : Set (Record g))) sufficient usesToRealize
      tested C epsilon)
    (hbill : ∀ g p, (cal g (wr g p) : ℝ) = epsilon g * ((kept g p).card : ℝ))
    (g0 : Context) (L : RecordLedger (D g0) (P g0) (Record g0))
    (hcost : ∀ a, L.cost a = Real.toNNReal (epsilon g0)) (hkept : L.kept = kept g0)
    (hsuff : L.sufficient = sufficient g0) (huse : L.usesToRealize = usesToRealize g0) :
    MarginalFloor (Context := Unit) (D := fun _ => D g0) (P := fun _ => P g0)
      (R := fun _ => Finset (Record g0)) (Record := fun _ => Record g0) (fun _ => L.wholeResource)
      (fun _ => L.calibration) (fun _ => L.maintained) (fun _ => L.sufficient)
      (fun _ => L.usesToRealize) (fun _ => tested g0) (fun _ => C g0) (fun _ => epsilon g0) := by
  have he : 0 < epsilon g0 := (hfloor g0).1
  obtain ⟨cost, k, s, u⟩ := L
  simp only at hcost hkept hsuff huse
  subst hkept hsuff huse
  have h0 : MarginalFloor (Context := Unit) (D := fun _ => D g0) (P := fun _ => P g0)
      (R := fun _ => R g0) (Record := fun _ => Record g0) (fun _ => wr g0) (fun _ => cal g0)
      (fun _ p => (↑(kept g0 p) : Set (Record g0))) (fun _ => sufficient g0)
      (fun _ => usesToRealize g0) (fun _ => tested g0) (fun _ => C g0) (fun _ => epsilon g0) :=
    fun _ => hfloor g0
  refine (marginalFloor_congr (Context := Unit) (D := fun _ => D g0) (P := fun _ => P g0)
    (R := fun _ => R g0) (R' := fun _ => Finset (Record g0)) (Record := fun _ => Record g0)
    (fun _ => wr g0) (fun _ => cal g0)
    (fun _ => RecordLedger.wholeResource ⟨cost, kept g0, sufficient g0, usesToRealize g0⟩)
    (fun _ => RecordLedger.calibration ⟨cost, kept g0, sufficient g0, usesToRealize g0⟩)
    (fun _ p => (↑(kept g0 p) : Set (Record g0))) (fun _ => sufficient g0)
    (fun _ => usesToRealize g0) (fun _ => tested g0) (fun _ => C g0) (fun _ => epsilon g0) ?_).1 h0
  intro _ p
  apply NNReal.eq
  rw [hbill g0 p, ledger_bill_of_constant_cost _ (Real.toNNReal (epsilon g0)) hcost p,
    Real.coe_toNNReal _ he.le]

/-- 5. On that ledger a family is counted exactly when it is counted on the original data there. -/
theorem ledgerCounted_iff_counted_on_the_same_bills {D P R Record : Type*} [DecidableEq D]
    (wr : P → R) (cal : R → NNReal) (L : RecordLedger D P Record)
    (hb : ∀ p, cal (wr p) = L.calibration (L.wholeResource p))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (tested : D → Prop) (C : ℝ) (dist : ι → D) :
    APFPaper5.K1.LedgerCounted L tested C dist ↔
      (familyAdmissible wr cal L.maintained L.sufficient L.usesToRealize C (Finset.univ.image dist) ∧
        (∀ i, tested (dist i)) ∧
        ∀ i, supportNovel wr cal L.maintained L.sufficient L.usesToRealize
          ((Finset.univ.erase i).image dist) (dist i)) := by
  unfold APFPaper5.K1.LedgerCounted
  simp only [familyAdmissible_congr wr cal L.wholeResource L.calibration L.maintained L.sufficient
      L.usesToRealize hb,
    supportNovel_congr wr cal L.wholeResource L.calibration L.maintained L.sufficient
      L.usesToRealize hb]

/-- 6. K1's two typed conditions for the ledger party score of a counted family, from B05's floor on
data whose bills are epsilon times the number of records kept. -/
theorem ledger_party_score_meets_K1_from_the_floor_on_the_same_bills
    {Context : Type*} {D P R Record : Context → Type*} [∀ g, DecidableEq (D g)]
    (wr : (g : Context) → P g → R g) (cal : (g : Context) → R g → NNReal)
    (kept : (g : Context) → P g → Finset (Record g))
    (sufficient : (g : Context) → P g → Set (Record g) → D g → Prop)
    (usesToRealize : (g : Context) → P g → D g → Set (Record g) → Prop)
    (tested : (g : Context) → D g → Prop) (C epsilon : Context → ℝ)
    (hfloor : MarginalFloor wr cal (fun g p => (↑(kept g p) : Set (Record g))) sufficient usesToRealize
      tested C epsilon)
    (hbill : ∀ g p, (cal g (wr g p) : ℝ) = epsilon g * ((kept g p).card : ℝ))
    (g0 : Context) [DecidableEq (Record g0)] [Fintype (Record g0)]
    (L : RecordLedger (D g0) (P g0) (Record g0))
    (hcost : ∀ a, L.cost a = Real.toNNReal (epsilon g0)) (hkept : L.kept = kept g0)
    (hsuff : L.sufficient = sufficient g0) (huse : L.usesToRealize = usesToRealize g0)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (havail : APFPaper5.K1.LedgerAvailable L (C g0)) (dist : ι → D g0)
    (hcounted : APFPaper5.K1.LedgerCounted L (tested g0) (C g0) dist) :
    APFPaper5.K1.IsBilinear (VP := ι → ℝ) (VE := ι → ℝ)
        (APFPaper5.K1.tableForm (APFPaper5.K1.ledgerPartyScore L dist)) ∧
      APFPaper5.K1.FaithfulNonnegDiagonal
        (APFPaper5.K1.tableForm (APFPaper5.K1.ledgerPartyScore L dist)) (LinearEquiv.refl ℝ (ι → ℝ)) :=
  APFPaper5.K1.ledger_counted_family_party_score_satisfies_K1 L (tested g0) (C g0) (epsilon g0)
    (ledger_floor_at_of_floor_on_the_same_bills wr cal kept sufficient usesToRealize tested C epsilon
      hfloor hbill g0 L hcost hkept hsuff huse)
    havail dist hcounted

end APFB05.BillCongr
