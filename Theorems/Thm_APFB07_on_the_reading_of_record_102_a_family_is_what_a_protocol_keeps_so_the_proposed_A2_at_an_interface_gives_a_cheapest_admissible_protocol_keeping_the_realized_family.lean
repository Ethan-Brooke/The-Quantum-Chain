/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-03; not gated, not reviewed,
 not released)
name: APFB07_on_the_reading_of_record_102_a_family_is_what_a_protocol_keeps_so_the_proposed_A2_at_an_interface_gives_a_cheapest_admissible_protocol_keeping_the_realized_family
title: On the reading of record 102, a family is what a protocol keeps: the proposed A2 at an interface gives a cheapest admissible protocol, one keeping the realized family, and a protocol is cheapest exactly when what it keeps is a cheapest admissible family
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-03 07:30 Pacific, to this seat: "Yes on your a2 question", answering
 call T7-P of the builder's T7 note of 07:22: whether the proposed A2's families are read as the sets of records
 protocols keep (record 102). The proposed forms of 11-28 (Def_APFB07Target_A2OverFamiliesThatSettleExactlyTheTarget
 ...): Interface, cost, Admissible, IsCheapestAmong, A2OverTargetFamilies. APFB07b.IsMinimum
 (Def_APF_B07b_DeclaredInput). B06 at 2026-11-28.1: each distinction has one record, the same in every protocol;
 a protocol draws a distinction exactly when it keeps that record; every process pays epsilon per record it keeps.
status: Every statement is about SUPPLIED data. The reading is typed as hypotheses: a protocol keeps a family of
 the interface's distinctions, its bill is that family's cost, a protocol is admissible at an interface when the
 family it keeps is admissible there, and every admissible family is kept by some protocol. The proposed forms
 are proposed, not certified, and A2's target is held (record 94).
statement: in words. At one interface, on the reading:
 1. If a family is a cheapest admissible family, every protocol that keeps it is a cheapest admissible protocol.
 2. If a protocol is a cheapest admissible protocol, the family it keeps is a cheapest admissible family.
 3. Over many interfaces: the proposed A2 gives a selection of protocols that, at every interface with an
    admissible family, keeps the realized family and is a cheapest admissible protocol.
note: So, on this reading, protocol selection needs no principle of its own: the proposed A2's one statement, at
 the level of families, carries to protocols. With the builder's derivation of 07:22 (a cheapest protocol exists
 from the bill and keeps exactly what its family needs), group A's twelve on protocol selection rest on the
 proposed A2 and the bill alone, wherever their families are served. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Definitions.Def_APF_B07b_DeclaredInput
import Definitions.Def_APFB07Target_A2OverFamiliesThatSettleExactlyTheTargetAndBWAsTheCountermodelsNegationWithRegimeRsSelection

set_option autoImplicit false

namespace APFB07.Record102

open APFB07Target

section OneInterface

variable (I : Interface ℝ) {P : Type*} (keptFam : P → Finset I.Dist) (bill : P → ℝ)

/-- 1. Every protocol keeping a cheapest admissible family is a cheapest admissible protocol. -/
theorem protocol_keeping_a_cheapest_family_is_cheapest (hbill : ∀ p, bill p = cost I (keptFam p))
    (F : Finset I.Dist) (hF : IsCheapestAmong I (Admissible I) F) (p : P) (hp : keptFam p = F) :
    APFB07b.IsMinimum (fun q => Admissible I (keptFam q)) bill p := by
  refine ⟨show Admissible I (keptFam p) from hp ▸ hF.1, fun q hq => ?_⟩
  rw [hbill, hbill, hp]
  exact hF.2 _ hq

/-- 2. A cheapest admissible protocol keeps a cheapest admissible family, where every admissible family is
kept by some protocol. -/
theorem cheapest_protocol_keeps_a_cheapest_family (hbill : ∀ p, bill p = cost I (keptFam p))
    (hkept : ∀ F, Admissible I F → ∃ q, keptFam q = F) (p : P)
    (hp : APFB07b.IsMinimum (fun q => Admissible I (keptFam q)) bill p) :
    IsCheapestAmong I (Admissible I) (keptFam p) := by
  refine ⟨hp.1, fun G hG => ?_⟩
  obtain ⟨q, hq⟩ := hkept G hG
  have h := hp.2 q (show Admissible I (keptFam q) from hq ▸ hG)
  rw [hbill, hbill, hq] at h
  exact h

end OneInterface

/-- 3. Over many interfaces, the proposed A2 gives a selection of protocols that, wherever an interface
has an admissible family, keeps the realized family and is a cheapest admissible protocol there. -/
theorem proposed_A2_gives_protocol_selection {ι : Type} (I : ι → Interface ℝ) {P : Type*}
    [Nonempty P] (keptFam : (i : ι) → P → Finset (I i).Dist) (bill : ι → P → ℝ)
    (hbill : ∀ i p, bill i p = cost (I i) (keptFam i p))
    (hkept : ∀ i F, Admissible (I i) F → ∃ q, keptFam i q = F)
    (realized : (i : ι) → Finset (I i).Dist) (hA2 : A2OverTargetFamilies I realized) :
    ∃ realizedP : ι → P, ∀ i, (∃ F, Admissible (I i) F) →
      keptFam i (realizedP i) = realized i ∧
        APFB07b.IsMinimum (fun q => Admissible (I i) (keptFam i q)) (bill i) (realizedP i) := by
  classical
  refine ⟨fun i => if h : ∃ q, keptFam i q = realized i then h.choose else Classical.arbitrary P,
    fun i hi => ?_⟩
  have hc := hA2 i hi
  have h : ∃ q, keptFam i q = realized i := hkept i _ hc.1
  simp only [dif_pos h]
  exact ⟨h.choose_spec, protocol_keeping_a_cheapest_family_is_cheapest (I i) (keptFam i) (bill i)
    (hbill i) _ hc _ h.choose_spec⟩

end APFB07.Record102
