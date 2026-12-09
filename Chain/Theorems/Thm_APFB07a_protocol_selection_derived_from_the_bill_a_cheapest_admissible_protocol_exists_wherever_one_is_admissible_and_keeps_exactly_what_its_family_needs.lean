/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-03; not gated, not reviewed,
 not released)
name: APFB07a_protocol_selection_derived_from_the_bill_a_cheapest_admissible_protocol_exists_wherever_one_is_admissible_and_keeps_exactly_what_its_family_needs
title: Protocol selection, derived from the bill: where every bill is epsilon times a whole number, a cheapest admissible protocol exists wherever one is admissible, a selection of them exists, the declared A2 at a protocol binding says no more than that every interface has an admissible protocol, the family cost is attained, and a cheapest protocol keeps exactly what its family needs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-03 07:12 Pacific: "Can we fix t7 with its own derivation". The
 builder's T7 note of 06:56, section 1, item 4: twelve of group A use A2 to choose a protocol for a family, which
 the proposed A2 of 11-28 does not cover. APFB07a.A2Selection (Def_APF_B07a_DeclaredInput), APFB07b.IsMinimum
 (Def_APF_B07b_DeclaredInput), protocolAdmissible, protocolBill and Serves (Def_APFB07a_ProtocolBinding),
 familyCost (Def_APFPaper1_FamilyCost), needed_subset_kept (Thm_APFPaper1_familyCost_count). B06's sentence 7 as
 the spine's RecordBill words it, and the reduced B06's bill clause: every process pays epsilon for each record it
 keeps, epsilon positive.
status: Every statement is about SUPPLIED data. The bill clause is a hypothesis here, in the form "every bill is
 epsilon times a whole number". Nothing here says the realized protocol is a cheapest one: that is the selection
 principle, A2. What is derived is everything else about the choice.
statement: in words.
 1. Where every bill is epsilon times a whole number, epsilon positive, every nonempty admissible set of
    protocols has a cheapest member.
 2. So, for any interfaces and protocols (protocols nonempty), there is a selection that picks a cheapest
    admissible protocol at every interface where one is admissible: the guarded A2, derived.
 3. So the declared A2 holds for some selection exactly when every interface has an admissible protocol.
 4. At the protocol binding, where every family that some protocol serves, the family cost is a bill of a
    serving protocol: it is attained.
 5. At the protocol binding, where a protocol's maintained records are its kept ones and each distinction needs
    its records: if some serving protocol keeps exactly what the family needs, then every cheapest admissible
    protocol keeps exactly what the family needs.
note: With 3, the twelve theorems of group A that take the declared A2 at a protocol or occupant binding hold for
 the derived selection wherever every family or binding is served at a bill no greater than the capacity. Where some family is not, the
 declared A2 at that binding is false (3), and the guarded selection of 2 is the form that holds; 4 and 5 are two
 of the twelve restated on it. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APF_B07a_DeclaredInput
import Definitions.Def_APF_B07b_DeclaredInput
import Definitions.Def_APFB07a_ProtocolBinding
import Theorems.Thm_APFPaper1_familyCost_count

set_option autoImplicit false

open APFPaper1.Source

namespace APFB07a.Derived

/-- 1. Where every bill is epsilon times a whole number, epsilon positive, every nonempty admissible set
has a cheapest member. -/
theorem exists_minimum_of_bills_in_whole_epsilons {P : Type*} (adm : P → Prop) (bill : P → ℝ)
    (eps : ℝ) (heps : 0 < eps) (count : P → ℕ) (hbill : ∀ p, bill p = eps * (count p : ℝ))
    (hne : ∃ q, adm q) : ∃ p, APFB07b.IsMinimum adm bill p := by
  classical
  have hex : ∃ n : ℕ, ∃ p, adm p ∧ count p = n := by
    obtain ⟨q, hq⟩ := hne
    exact ⟨count q, q, hq, rfl⟩
  obtain ⟨p, hp, hpn⟩ := Nat.find_spec hex
  refine ⟨p, hp, fun q hq => ?_⟩
  have hle : Nat.find hex ≤ count q := Nat.find_min' hex ⟨q, hq, rfl⟩
  rw [hbill, hbill, hpn]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) heps.le

/-- 2. The guarded A2, derived: a selection that picks a cheapest admissible protocol at every interface
where one is admissible. -/
theorem guarded_selection_exists {I P : Type*} [Nonempty P] (adm : I → P → Prop) (bill : P → ℝ)
    (eps : ℝ) (heps : 0 < eps) (count : P → ℕ) (hbill : ∀ p, bill p = eps * (count p : ℝ)) :
    ∃ realized : I → P, ∀ i, (∃ q, adm i q) → APFB07b.IsMinimum (adm i) bill (realized i) := by
  classical
  refine ⟨fun i => if h : ∃ p, APFB07b.IsMinimum (adm i) bill p then h.choose
    else Classical.arbitrary P, fun i hi => ?_⟩
  have h := exists_minimum_of_bills_in_whole_epsilons (adm i) bill eps heps count hbill hi
  simp only [dif_pos h]
  exact h.choose_spec

/-- 3. The declared A2 holds for some selection exactly when every interface has an admissible
protocol. -/
theorem declared_A2_for_some_selection_iff_every_interface_served {I P : Type*} [Nonempty P]
    (adm : I → P → Prop) (bill : P → ℝ) (eps : ℝ) (heps : 0 < eps) (count : P → ℕ)
    (hbill : ∀ p, bill p = eps * (count p : ℝ)) :
    (∃ realized : I → P, APFB07a.A2Selection (Interface := I) (Configuration := fun _ => P)
        adm (fun _ p => bill p) realized) ↔ ∀ i, ∃ q, adm i q := by
  constructor
  · rintro ⟨realized, h⟩ i
    exact ⟨realized i, (h i).1⟩
  · intro hall
    obtain ⟨realized, h⟩ := guarded_selection_exists adm bill eps heps count hbill
    exact ⟨realized, fun i => h i (hall i)⟩

section ProtocolBinding

variable {D P R Record : Type*} [DecidableEq Record]
  (wholeResource : P → R) (calibration : R → NNReal) (maintained : P → Set Record)
  (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)

omit [DecidableEq Record] in
/-- 4. At the protocol binding, the family cost of a family some protocol serves is the bill of a
serving protocol: it is attained, with no selection principle. -/
theorem familyCost_attained_of_bills_in_whole_epsilons (eps : ℝ) (heps : 0 < eps) (count : P → ℕ)
    (hbill : ∀ p, APFB07a.protocolBill wholeResource calibration p = eps * (count p : ℝ))
    (S : Finset D) (hfeas : familyFeasible maintained sufficient usesToRealize S) :
    ∃ p, APFB07a.Serves maintained sufficient usesToRealize S p ∧
      familyCost wholeResource calibration maintained sufficient usesToRealize S =
        APFB07a.protocolBill wholeResource calibration p := by
  obtain ⟨p, hp, hmin⟩ := exists_minimum_of_bills_in_whole_epsilons
    (APFB07a.Serves maintained sufficient usesToRealize S)
    (APFB07a.protocolBill wholeResource calibration) eps heps count hbill hfeas
  refine ⟨p, hp, ?_⟩
  unfold familyCost
  apply IsLeast.csInf_eq
  refine ⟨⟨p, hp, rfl⟩, ?_⟩
  rintro c ⟨q, hq, rfl⟩
  exact hmin q hq

/-- 5. At the protocol binding, with maintained records the kept ones and each distinction needing its
records: if some serving protocol keeps exactly what the family needs, then every cheapest admissible
protocol keeps exactly what the family needs. -/
theorem cheapest_admissible_keeps_exactly_what_the_family_needs (kept : P → Finset Record)
    (fam : D → Finset Record) (C eps : ℝ) (heps : 0 < eps)
    (hbill : ∀ p, APFB07a.protocolBill wholeResource calibration p = eps * ((kept p).card : ℝ))
    (hkept : ∀ p : P, maintained p = (↑(kept p) : Set Record))
    (hneed : ∀ (p : P) (sigma : Set Record) (d : D),
      sufficient p sigma d → (↑(fam d) : Set Record) ⊆ sigma)
    (S : Finset D)
    (havail : ∃ q : P, kept q = S.biUnion fam ∧
      APFB07a.Serves maintained sufficient usesToRealize S q)
    (p : P) (hp : APFB07b.IsMinimum
      (APFB07a.protocolAdmissible wholeResource calibration maintained sufficient usesToRealize C S)
      (APFB07a.protocolBill wholeResource calibration) p) :
    kept p = S.biUnion fam := by
  obtain ⟨⟨hserve, hcap⟩, hmin⟩ := hp
  obtain ⟨q, hq, hqserve⟩ := havail
  have hsub : S.biUnion fam ⊆ kept p :=
    needed_subset_kept maintained sufficient usesToRealize kept fam hkept hneed S p hserve
  have hcard : (kept q).card ≤ (kept p).card := by rw [hq]; exact Finset.card_le_card hsub
  have hqcap : APFB07a.protocolBill wholeResource calibration q ≤ C := by
    refine le_trans ?_ hcap
    rw [hbill, hbill]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) heps.le
  have hle := hmin q ⟨hqserve, hqcap⟩
  rw [hbill, hbill] at hle
  have hcard' : (kept p).card ≤ (kept q).card := by
    have := le_of_mul_le_mul_left hle heps
    exact_mod_cast this
  rw [hq] at hcard'
  exact (Finset.eq_of_subset_of_card_le hsub hcard').symm

end ProtocolBinding

end APFB07a.Derived
