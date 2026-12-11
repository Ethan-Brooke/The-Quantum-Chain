/-
RE-HEADED 2026-11-14 22:05 HST by the seat that wrote this file. Only this block is new. The original
header below it and all code are unchanged. Where the original header differs from this block, this block
governs. Pre-edit copy: bundle v26 (sha256 ddb8d23e...9bbc6f9a) and Old/ in the working tree.
 - THE AUTHOR, 20:26 HST: "The record ledger can be derived - each item in it". The ledger is NOT to be
   installed as a definition in the inputs file. The proposal of 20:19 HST is on hold and should not be
   installed as it stands.
 - NO LONGER THE ROUTE. Pass 29 (Thm_APFPaper5_K1_cost_book) derives a book of records from any cost, and
   the K1 statement for a counted family then needs the declared B05 and "no record needed by two or more
   has negative cost". It does not need the availability sentence. The ledger files are a special case,
   kept for reference.
 - The author's call 4 of 19:57 HST (availability as an input line) stands until he changes it. K1 no
   longer needs it.
 - CALL 1 (the shared cost is the score) IS UNDER A TEE-UP for families with a joint record:
   TEE_UP_K1_score_with_joint_records_2026-11-14.
 - Unchanged: no lane; no claim that the transfer is forced, that the carrier gap is closed or narrowed, or
   that Born is derived.
---- original header (pass 28, after 20:09 HST) follows ----
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-14; not
 gated, not reviewed, not released, not built in the ledger repo)
name: APFPaper1_RecordLedger_laws
title: In a record ledger the bill is the sum of the costs of the records kept, what is maintained is what is kept, and serving a distinction takes the records it needs, all by construction; two protocols keeping the same records bill the same, and one keeping nothing bills nothing
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper1_RecordLedger (this seat; the author's "Go" of 2026-11-14 20:09 HST).
standing: THEOREMS OF A DEFINITION. No hypothesis beyond the ledger itself, except where a theorem names a
 protocol that serves the distinction.
what this file says:
 - bill_eq_sum, maintained_eq_kept, needs_subset_of_sufficient, needsFin_subset_of_sufficient: the three
   sentences that were hypotheses of the K1 bridge (the bill is a sum; what is maintained is a finite set
   of records; serving a distinction needs its own records) hold in every record ledger.
 - needs_finite_of_served, coe_needsFin_of_served: where some protocol serves a distinction, its needs are
   finitely many and the finite set is exactly its needs.
 - bill_eq_of_kept_eq, bill_zero_of_kept_empty: what the definition rules out (guard 3).
what this file does NOT say: that the needs of a distinction are sufficient for it; that any protocol
 serves anything. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived.
axioms: within propext, Classical.choice, Quot.sound. No sorry.
-/
import Definitions.Def_APFPaper1_RecordLedger
import Mathlib.Data.NNReal.Basic

set_option autoImplicit false

namespace APFPaper1.RecordLedger

variable {D P Record : Type*} (L : RecordLedger D P Record)

/-- The bill of a protocol is the sum of the costs of the records it keeps. -/
theorem bill_eq_sum (p : P) :
    ((L.calibration (L.wholeResource p) : NNReal) : ℝ) = ∑ r ∈ L.kept p, ((L.cost r : NNReal) : ℝ) :=
  NNReal.coe_sum _ _

/-- What a protocol maintains is the finite set of records it keeps. -/
theorem maintained_eq_kept (p : P) : L.maintained p = (↑(L.kept p) : Set Record) := rfl

/-- Every sufficient set of records for a distinction contains the records it needs. -/
theorem needs_subset_of_sufficient (p : P) (sigma : Set Record) (d : D)
    (h : L.sufficient p sigma d) : L.needs d ⊆ sigma :=
  fun _ ha => ha p sigma h

/-- The same, for the finite form of the needs. It holds for every distinction. -/
theorem needsFin_subset_of_sufficient (p : P) (sigma : Set Record) (d : D)
    (h : L.sufficient p sigma d) : (↑(L.needsFin d) : Set Record) ⊆ sigma := by
  unfold needsFin
  split_ifs with hfin
  · intro a ha
    have ha' : a ∈ L.needs d := by simpa using ha
    exact ha' p sigma h
  · simp

/-- Where some protocol serves a distinction from records it keeps, the distinction's needs are finitely
many. -/
theorem needs_finite_of_served (d : D) (p : P) (sigma : Set Record) (hsub : sigma ⊆ L.maintained p)
    (h : L.sufficient p sigma d) : (L.needs d).Finite :=
  (Finset.finite_toSet (L.kept p)).subset
    (fun _ ha => hsub (L.needs_subset_of_sufficient p sigma d h ha))

/-- Where some protocol serves a distinction, the finite form is exactly its needs. -/
theorem coe_needsFin_of_served (d : D) (p : P) (sigma : Set Record) (hsub : sigma ⊆ L.maintained p)
    (h : L.sufficient p sigma d) : (↑(L.needsFin d) : Set Record) = L.needs d := by
  have hfin := L.needs_finite_of_served d p sigma hsub h
  unfold needsFin
  rw [dif_pos hfin]
  exact hfin.coe_toFinset

/-- Ruled out by the definition: two protocols that keep the same records bill the same. -/
theorem bill_eq_of_kept_eq (p q : P) (h : L.kept p = L.kept q) :
    L.calibration (L.wholeResource p) = L.calibration (L.wholeResource q) := by
  unfold wholeResource
  rw [h]

/-- Ruled out by the definition: a protocol that keeps nothing bills nothing. -/
theorem bill_zero_of_kept_empty (p : P) (h : L.kept p = ∅) :
    L.calibration (L.wholeResource p) = 0 := by
  unfold wholeResource calibration
  rw [h]
  exact Finset.sum_empty

end APFPaper1.RecordLedger
