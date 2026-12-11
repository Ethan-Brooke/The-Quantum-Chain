/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFPaper1_where_every_bill_is_a_whole_number_a_family_that_can_be_held_has_a_cheapest_protocol_and_B05s_floor_of_one_holds
title: Where every protocol's bill is a whole number, a family that some protocol holds has a cheapest protocol and its cost is a whole number, and B05's floor of one holds for every added distinction that is support-novel
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 20:14 Pacific time: "Let’s get these all fixed then move on". A
 direction. No ruling. The vocabulary is Def_APFPaper1_FamilyCost's; the floor's shape is B05's
 MarginalFloor (Def_APF_B05_DeclaredInput_r2) with epsilon one, said of one context.
status: A statement about any source data whose bills are whole numbers. It assumes nothing about records,
 rows or places. It does not say that bills are whole numbers anywhere; a consumer must show that.
statement: in words.
 1. A family cost is never below nought.
 2. Where bills are whole numbers and some protocol holds a family, a protocol holds it at exactly its
    family cost, and that cost is a whole number.
 3. A protocol that holds a family with one more member holds the family.
 4. So where bills are whole numbers, adding a distinction that is support-novel over a family raises the
    family cost by at least one, whenever some protocol holds the larger family.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFPaper1_FamilyCost
import Mathlib.Data.Nat.Find
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace APFPaper1.Source

section whole
variable {D P R Record : Type*}
variable (wholeResource : P → R) (calibration : R → NNReal)
  (maintained : P → Set Record)
  (sufficient : P → Set Record → D → Prop)
  (usesToRealize : P → D → Set Record → Prop)

/-- 1. A family cost is never below nought. -/
theorem a_family_cost_is_never_below_nought (S : Finset D) :
    0 ≤ familyCost wholeResource calibration maintained sufficient usesToRealize S := by
  unfold familyCost
  apply Real.sInf_nonneg
  rintro c ⟨p, _, rfl⟩
  exact NNReal.coe_nonneg _

/-- 2. Where bills are whole numbers, a family that some protocol holds is held at its cost, and its cost
is a whole number. -/
theorem where_bills_are_whole_a_held_family_has_a_cheapest_protocol
    (hwhole : ∀ p : P, ∃ n : ℕ, (calibration (wholeResource p) : ℝ) = n)
    (S : Finset D) (hS : familyFeasible maintained sufficient usesToRealize S) :
    ∃ (p : P) (n : ℕ),
      (∀ d ∈ S, ∃ sigma : Set Record,
        sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma) ∧
      (calibration (wholeResource p) : ℝ) = n ∧
      familyCost wholeResource calibration maintained sufficient usesToRealize S = n := by
  classical
  set A : Set ℝ := {c : ℝ | ∃ p : P,
    (∀ d ∈ S, ∃ sigma : Set Record,
      sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma) ∧
    (calibration (wholeResource p) : ℝ) = c} with hA
  have hex : ∃ n : ℕ, ((n : ℕ) : ℝ) ∈ A := by
    obtain ⟨p, hp⟩ := hS
    obtain ⟨n, hn⟩ := hwhole p
    exact ⟨n, p, hp, hn⟩
  have hm := Nat.find_spec hex
  have hleast : IsLeast A ((Nat.find hex : ℕ) : ℝ) := by
    refine ⟨hm, ?_⟩
    rintro c ⟨p, hp, rfl⟩
    obtain ⟨n, hn⟩ := hwhole p
    rw [hn]
    have hmem : ((n : ℕ) : ℝ) ∈ A := ⟨p, hp, hn⟩
    exact_mod_cast Nat.find_min' hex hmem
  obtain ⟨p, hp, hpc⟩ := hm
  refine ⟨p, Nat.find hex, hp, hpc, ?_⟩
  show sInf A = _
  exact hleast.csInf_eq

/-- 3. A protocol that holds a family with one more member holds the family. -/
theorem a_protocol_that_holds_the_larger_family_holds_the_family [DecidableEq D]
    (S : Finset D) (d : D) (p : P)
    (hp : ∀ e ∈ insert d S, ∃ sigma : Set Record,
      sigma ⊆ maintained p ∧ sufficient p sigma e ∧ usesToRealize p e sigma) :
    ∀ e ∈ S, ∃ sigma : Set Record,
      sigma ⊆ maintained p ∧ sufficient p sigma e ∧ usesToRealize p e sigma :=
  fun e he => hp e (Finset.mem_insert_of_mem he)

/-- 4. Where bills are whole numbers, B05's floor of one holds: a support-novel distinction added to a
family raises its cost by at least one, whenever some protocol holds the larger family. -/
theorem where_bills_are_whole_a_support_novel_distinction_raises_the_cost_by_at_least_one
    [DecidableEq D]
    (hwhole : ∀ p : P, ∃ n : ℕ, (calibration (wholeResource p) : ℝ) = n)
    (S : Finset D) (d : D)
    (hSd : familyFeasible maintained sufficient usesToRealize (insert d S))
    (hnov : supportNovel wholeResource calibration maintained sufficient usesToRealize S d) :
    (1 : ℝ) ≤ familyCost wholeResource calibration maintained sufficient usesToRealize (insert d S) -
      familyCost wholeResource calibration maintained sufficient usesToRealize S := by
  obtain ⟨q, n', hq, hqn, hcq⟩ :=
    where_bills_are_whole_a_held_family_has_a_cheapest_protocol wholeResource calibration maintained
      sufficient usesToRealize hwhole (insert d S) hSd
  have hqS := a_protocol_that_holds_the_larger_family_holds_the_family maintained sufficient
    usesToRealize S d q hq
  obtain ⟨p, m, hp, hpm, hcp⟩ :=
    where_bills_are_whole_a_held_family_has_a_cheapest_protocol wholeResource calibration maintained
      sufficient usesToRealize hwhole S ⟨q, hqS⟩
  have hle : familyCost wholeResource calibration maintained sufficient usesToRealize S ≤
      (calibration (wholeResource q) : ℝ) := by
    apply csInf_le
    · exact ⟨0, by rintro x ⟨r, _, rfl⟩; exact NNReal.coe_nonneg _⟩
    · exact ⟨q, hqS, rfl⟩
  rw [hcq, hcp]
  rw [hcp, hqn] at hle
  have hmn : m ≤ n' := by exact_mod_cast hle
  by_contra hlt0
  have hlt := not_le.mp hlt0
  have hnm : n' ≤ m := by
    have h1 : (n' : ℝ) < (m : ℝ) + 1 := by linarith
    have h2 : n' < m + 1 := by exact_mod_cast h1
    omega
  obtain ⟨eta, heta, hno⟩ := hnov
  have hbill : (calibration (wholeResource q) : ℝ) ≤
      familyCost wholeResource calibration maintained sufficient usesToRealize S + eta := by
    rw [hcp, hqn]
    have : (n' : ℝ) ≤ m := by exact_mod_cast hnm
    linarith
  obtain ⟨sigma, hsig, hsuf, _⟩ := hq d (Finset.mem_insert_self d S)
  exact hno q hqS hbill ⟨sigma, hsig, hsuf⟩

end whole

end APFPaper1.Source
