/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-16; not
 gated, not reviewed, not released, not bundled, not built in the ledger repo, not built on the build
 machine)
name: APFPaper5_K1_support_novel_of_own_record
title: With the occupant statement in full, a distinction that needs a record a family does not need is support-novel over that family, provided that a protocol which keeps records sufficient for a distinction serves it
inputs_revision: 2026-11-14.1 (the occupant statement and the sentence on sufficiency are NOT installed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-16 15:09 HST: "5-12 as advised", call 12B of TEE_UP_open_decisions_2026-11-16:
 "does a record of one's own give support novelty? Derive or build a world."
 CONSULTED FIRST. Paper 1 Supplement v9.28: 1824 (support-novel: realizing d "requires a maintained record
 that no near-optimal admissible joint protocol for S already carries"); 2625 (Definition, record support:
 the support assignment of a protocol is what the protocol USES to realize d; support novelty is that no
 near-optimal protocol for S "maintains records sufficient to realize d"); 2526-2530 (charged carriage:
 a protocol that maintains records sufficient to realize a witness bears that witness's load; a clause of
 support-independent resolution, not of the eight). Codebank: apf/kappa_int_bounds.py (support-novel and
 support-independent are "physical hypotheses not certified"). Existing Lean:
 Thm_APFPaper1_supportNovel_of_private_record (this seat, 2026-11-14: the same conclusion on a record
 ledger, from a bill law for EVERY protocol, OWN RECORDS in the strong form "any set sufficient for d
 contains the records d needs", and availability at S); Thm_APFPaper5_K1_record_model_bridge (builder
 seat: the record model); Thm_APFPaper5_K1_counted_from_the_occupant_statement (pass 83: the other
 direction, from the occupant statement and SufficiencyCarries).
what is new here: the hypothesis KeptSufficientServes, and that with the occupant statement in full it is
 enough. NOT RULED, NOT ADOPTED. In the typed vocabulary of the declared forms "sufficient" and "uses to
 realize" are two relations and nothing among the eight ties them (Thm_APFB06_kept_not_used_world shows a
 world meeting the eight, the occupant statement in full and the sentence on sufficiency where a protocol
 keeps a record sufficient for a distinction and does not serve it, and where this theorem's conclusion
 fails).
consumes_inputs: none. The occupant statement is a HYPOTHESIS of every theorem here and is not installed.
 KeptSufficientServes is a HYPOTHESIS. B05 is NOT used. No bill law for protocols other than the
 occupants of parts is used.
theorems:
 - (supportNovel_of_own_record) with the occupant statement in full (parts held exactly, each record the
   occupant keeps costs eps, holding nothing costs nothing) and KeptSufficientServes: where S and d are
   among the occupant's distinctions and d, held alone, needs a record that S does not need, d is
   support-novel over S.
 - (supportNovel_of_hasOwnPaidRecord) so for an indexed family of the occupant's distinctions with the
   own-record clause, each member is support-novel over the others.
 - (novel_iff_own_record) so with SufficiencyCarries as well, for a family of the occupant's
   distinctions, "each member is support-novel over the others" and "each member has a record of its
   own" are the same condition.
the proof in one line: adding d to S adds a needed record, so by the count the cost rises by at least
 eps; a protocol near the cost of S that kept records sufficient for d would serve S with d, at less than
 that.
not claimed:
 - KeptSufficientServes itself, or that the Supplement means it.
 - That the occupant statement is installed or true of the physical data.
 - That Paper 5's obligation K1 is discharged. Anything about orientation, a hold, a turn or K3.
 - No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
   is derived.
axioms: within propext, Classical.choice, Quot.sound. No sorry.
-/
import Theorems.Thm_APFPaper5_K1_counted_from_the_occupant_statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open APFPaper1.Source

namespace APFPaper5.K1

section
variable {D P R Record : Type*} [DecidableEq D]
variable (wholeResource : P → R) (calibration : R → NNReal) (maintained : P → Set Record)
  (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
  (cost : Record → ℝ)

/-- A protocol that keeps records sufficient for a distinction serves that distinction: it has a
maintained sufficient set that it uses to realize it. -/
def KeptSufficientServes : Prop :=
  ∀ (p : P) (d : D), (∃ sigma : Set Record, sigma ⊆ maintained p ∧ sufficient p sigma d) →
    ∃ tau : Set Record, tau ⊆ maintained p ∧ sufficient p tau d ∧ usesToRealize p d tau

/-- With the occupant statement in full and kept-sufficient-serves: a distinction of the occupant that,
held alone, needs a record a family of the occupant's distinctions does not need is support-novel over
that family. B05 is not used. -/
theorem supportNovel_of_own_record (eps : ℝ) (p : P) (S0 : Finset D)
    (hst : OccupantHoldsWithPartsAtUnit wholeResource calibration maintained sufficient usesToRealize
      cost eps p S0)
    (hfree : HoldingNothingFree wholeResource calibration maintained)
    (huse : KeptSufficientServes maintained sufficient usesToRealize)
    (S : Finset D) (d : D) (hS : S ⊆ S0) (hd : d ∈ S0) (a : Record)
    (ha : a ∈ sourceNeeds maintained sufficient usesToRealize {d})
    (hna : a ∉ sourceNeeds maintained sufficient usesToRealize S) :
    supportNovel wholeResource calibration maintained sufficient usesToRealize S d := by
  have heps : 0 < eps := hst.2.1
  have hT : insert d S ⊆ S0 := Finset.insert_subset hd hS
  obtain ⟨N, hN, hcS⟩ := part_cost_eq_count_all wholeResource calibration maintained sufficient
    usesToRealize cost eps p S0 S hst hfree hS
  obtain ⟨M, hM, hcT⟩ := part_cost_eq_count_all wholeResource calibration maintained sufficient
    usesToRealize cost eps p S0 (insert d S) hst hfree hT
  have hNM : N ⊆ M := by
    intro x hx
    have hx' : x ∈ sourceNeeds maintained sufficient usesToRealize S := by
      rw [← hN]
      exact Finset.mem_coe.mpr hx
    have hx'' : x ∈ sourceNeeds maintained sufficient usesToRealize (insert d S) :=
      sourceNeeds_mono maintained sufficient usesToRealize (Finset.subset_insert d S) hx'
    rw [← hM] at hx''
    exact Finset.mem_coe.mp hx''
  have haM : a ∈ M := by
    have h1 : a ∈ sourceNeeds maintained sufficient usesToRealize (insert d S) :=
      sourceNeeds_mono maintained sufficient usesToRealize
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self d S)) ha
    rw [← hM] at h1
    exact Finset.mem_coe.mp h1
  have haN : a ∉ N := by
    intro h
    apply hna
    rw [← hN]
    exact Finset.mem_coe.mpr h
  have hlt : N.card < M.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hNM, fun h => haN (h ▸ haM)⟩)
  have hcard : ((N.card : ℝ) + 1) ≤ (M.card : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  have hcost : familyCost wholeResource calibration maintained sufficient usesToRealize S + eps ≤
      familyCost wholeResource calibration maintained sufficient usesToRealize (insert d S) := by
    rw [hcS, hcT]
    have h1 : ((N.card : ℝ) + 1) * eps ≤ (M.card : ℝ) * eps :=
      mul_le_mul_of_nonneg_right hcard heps.le
    have h2 : ((N.card : ℝ) + 1) * eps = (N.card : ℝ) * eps + eps := by ring
    linarith
  refine ⟨eps / 2, by linarith, fun q hq hbill => ?_⟩
  rintro ⟨sigma, hsub, hsuf⟩
  obtain ⟨tau, htau, htsuf, htuse⟩ := huse q d ⟨sigma, hsub, hsuf⟩
  have hserve : ∀ e ∈ insert d S, ∃ s : Set Record,
      s ⊆ maintained q ∧ sufficient q s e ∧ usesToRealize q e s := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact ⟨tau, htau, htsuf, htuse⟩
    · exact hq e he'
  have hle : familyCost wholeResource calibration maintained sufficient usesToRealize (insert d S) ≤
      (calibration (wholeResource q) : ℝ) :=
    csInf_le ⟨0, by rintro c ⟨r, _, rfl⟩; exact NNReal.coe_nonneg _⟩ ⟨q, hserve, rfl⟩
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- So for an indexed family of the occupant's distinctions with the own-record clause, for any cost of
records, each member is support-novel over the others. -/
theorem supportNovel_of_hasOwnPaidRecord (eps : ℝ) (p : P) (S0 : Finset D)
    (hst : OccupantHoldsWithPartsAtUnit wholeResource calibration maintained sufficient usesToRealize
      cost eps p S0)
    (hfree : HoldingNothingFree wholeResource calibration maintained)
    (huse : KeptSufficientServes maintained sufficient usesToRealize)
    (w : Record → ℝ) (dist : ι → D) (hin : ∀ i, dist i ∈ S0)
    (hown : SourceHasOwnPaidRecord w maintained sufficient usesToRealize dist) :
    ∀ i, supportNovel wholeResource calibration maintained sufficient usesToRealize
      ((Finset.univ.erase i).image dist) (dist i) := by
  intro i
  obtain ⟨a, _, ha, hna⟩ := hown i
  have hrest : (Finset.univ.erase i).image dist ⊆ S0 := by
    intro d hd
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd
    exact hin j
  exact supportNovel_of_own_record wholeResource calibration maintained sufficient usesToRealize cost
    eps p S0 hst hfree huse _ (dist i) hrest (hin i) a ha hna

/-- With the occupant statement in full, sufficiency the records' own, and kept-sufficient-serves: for a
family of the occupant's distinctions, each member is support-novel over the others exactly when each
has a record of its own that costs something. -/
theorem novel_iff_own_record (eps : ℝ) (p : P) (S0 : Finset D)
    (hst : OccupantHoldsWithPartsAtUnit wholeResource calibration maintained sufficient usesToRealize
      cost eps p S0)
    (hfree : HoldingNothingFree wholeResource calibration maintained)
    (hcar : SufficiencyCarries maintained sufficient)
    (huse : KeptSufficientServes maintained sufficient usesToRealize)
    (dist : ι → D) (hin : ∀ i, dist i ∈ S0) :
    (∀ i, supportNovel wholeResource calibration maintained sufficient usesToRealize
        ((Finset.univ.erase i).image dist) (dist i)) ↔
      SourceHasOwnPaidRecord cost maintained sufficient usesToRealize dist :=
  ⟨fun h => hasOwnPaidRecord_of_occupant_statement wholeResource calibration maintained sufficient
      usesToRealize cost eps p S0 hst hfree hcar dist hin h,
    fun h => supportNovel_of_hasOwnPaidRecord wholeResource calibration maintained sufficient
      usesToRealize cost eps p S0 hst hfree huse cost dist hin h⟩

end

end APFPaper5.K1
