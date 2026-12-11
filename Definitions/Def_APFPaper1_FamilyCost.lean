/-
APF Foundation Ledger — definition node (Batch 1, shared vocabulary)
name: APFPaper1_FamilyCost
title: Family cost, feasibility, admissibility and support novelty on source data
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.27:1744-1757,1763-1782,1851-1862,2188-2221,2615-2617. One shared encoding of the
 source symbols familyCost / familyFeasible / familyAdmissible / supportNovel. B03 retains its predicate body.
 B05 adds the author-approved tested guard; tested := True recovers the canonical ledger scope.
 Both re-registered inputs import this module (author rulings 2026-11-11).
statement: On source protocol, record and whole-account data, familyCost S is the real infimum of the calibrated
 whole-resource bills of the protocols serving S; familyFeasible S says some protocol serves S; familyAdmissible C S
 adds familyCost S ≤ C; supportNovel S d says some positive window eta excludes carried sufficient support for d from
 every S-serving protocol priced within familyCost S + eta.
-/
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Finset.Insert

set_option autoImplicit false
namespace APFPaper1.Source

/-- The infimal calibrated whole-resource bill over the protocols that serve S from their own
maintained sufficient support. Source data only: no law on the data is assumed. -/
noncomputable def familyCost
 {D P R Record : Type*}
 (wholeResource : P → R) (calibration : R → NNReal)
 (maintained : P → Set Record)
 (sufficient : P → Set Record → D → Prop)
 (usesToRealize : P → D → Set Record → Prop) (S : Finset D) : ℝ :=
 sInf {c : ℝ | ∃ p : P,
 (∀ d ∈ S, ∃ sigma : Set Record,
 sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma) ∧
 (calibration (wholeResource p) : ℝ) = c}

/-- Some protocol serves every member of S from its own maintained sufficient support. -/
def familyFeasible {D P Record : Type*}
 (maintained : P → Set Record)
 (sufficient : P → Set Record → D → Prop)
 (usesToRealize : P → D → Set Record → Prop) (S : Finset D) : Prop :=
 ∃ p : P, ∀ d ∈ S, ∃ sigma : Set Record,
 sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma

/-- Feasible and within the context capacity C: ledger admissibility of a family (Supplement 1763-1776;
the alignment-level form at 1851-1862 is stated there to be the same inequality). -/
def familyAdmissible {D P R Record : Type*}
 (wholeResource : P → R) (calibration : R → NNReal)
 (maintained : P → Set Record)
 (sufficient : P → Set Record → D → Prop)
 (usesToRealize : P → D → Set Record → Prop) (C : ℝ) (S : Finset D) : Prop :=
 familyFeasible maintained sufficient usesToRealize S ∧
 familyCost wholeResource calibration maintained sufficient usesToRealize S ≤ C

/-- Support novelty of d over S in a positive near-optimal window (Supplement 2615-2617). -/
def supportNovel {D P R Record : Type*}
 (wholeResource : P → R) (calibration : R → NNReal)
 (maintained : P → Set Record)
 (sufficient : P → Set Record → D → Prop)
 (usesToRealize : P → D → Set Record → Prop) (S : Finset D) (d : D) : Prop :=
 ∃ eta : ℝ, 0 < eta ∧ ∀ p : P,
 (∀ e ∈ S, ∃ sigma : Set Record,
 sigma ⊆ maintained p ∧ sufficient p sigma e ∧ usesToRealize p e sigma) →
 (calibration (wholeResource p) : ℝ) ≤
 familyCost wholeResource calibration maintained sufficient usesToRealize S + eta →
 ¬ ∃ sigma : Set Record, sigma ⊆ maintained p ∧ sufficient p sigma d

end APFPaper1.Source

