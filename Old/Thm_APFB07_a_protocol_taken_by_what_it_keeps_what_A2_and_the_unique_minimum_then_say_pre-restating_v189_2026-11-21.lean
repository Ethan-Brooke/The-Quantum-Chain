/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFB07_a_protocol_taken_by_what_it_keeps_what_A2_and_the_unique_minimum_then_say
title: Where the price of a protocol depends only on what it keeps: A2's declared form said of protocols and said of what they keep are the same statement; the unique minimum said of what they keep says exactly that a cheapest protocol exists and all cheapest protocols keep the same
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author's two words on what A2 ranges over: 2026-11-13 16:14 HST, "Yes
 protocol is binding, at the interface it's the occupants alignment as determined by the protocol?"
 (RULING_A2_protocol_binding_2026-11-13, read in full); and 2026-11-20 10:42 HST, "Yes", to "Is a
 configuration what is kept?" (RULING_a_configuration_is_what_is_kept_2026-11-20, with its addendum).
 Def_APF_B07a_DeclaredInput and Def_APF_B07b_DeclaredInput, read in pass 103. Paper 0 v6.3.2 (sha256
 begins 599be4c4ec4c87ea), on the build machine, by search: the lines that say what a configuration
 is. The pull-back seat's memo on its pass 118, sections 3 to 6, as a search returned them.
status: PROVED, general. One NAMED CONDITION: the price of a protocol is the cost of what it keeps.
 With epsilon a record that is the seventh sentence of the reduced B06 as the author worded it, with
 a record kept twice counted once. Nothing here says which reading of "configuration" is the
 source's. That is the author's, and it is teed up
 (TEE_UP_what_a_configuration_is_for_A2_and_BW_2026-11-20). No declared input is consumed.
consumes_inputs: none in a declared form.
statement: for any interfaces, protocols and admissibility of a protocol at an interface, any
 "what it keeps" and any cost of what is kept:
 - (A2_of_protocols_gives_A2_of_what_they_keep) and
   (A2_of_what_is_kept_gives_A2_of_protocols_that_keep_it): the two forms of A2 follow from each
   other.
 - (the_unique_minimum_of_what_is_kept_says_the_cheapest_protocols_keep_the_same): the unique
   minimum said of what is kept holds exactly when at every interface some admissible protocol is
   cheapest and every cheapest admissible protocol keeps what it keeps.
not claimed: that the price depends only on what is kept in the source; which reading is the
 source's. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APF_B07a_DeclaredInput
import Definitions.Def_APF_B07b_DeclaredInput

set_option autoImplicit false

namespace APFB07a

section

variable {ι P K : Type*}
variable (adm : ι → P → Prop) (bill : P → ℝ) (kept : P → K) (cost : K → ℝ)

/-- A2 said of protocols gives A2 said of what they keep, with what the realized protocol keeps as
the realized configuration. -/
theorem A2_of_protocols_gives_A2_of_what_they_keep
    (hbill : ∀ p, bill p = cost (kept p)) (realized : ι → P)
    (h : A2Selection (Interface := ι) (Configuration := fun _ => P) adm (fun _ p => bill p)
      realized) :
    A2Selection (Interface := ι) (Configuration := fun _ => K)
      (fun i k => ∃ p : P, kept p = k ∧ adm i p) (fun _ k => cost k)
      (fun i => kept (realized i)) := by
  intro i
  refine ⟨⟨realized i, rfl, (h i).1⟩, ?_⟩
  rintro G ⟨q, rfl, hq⟩
  have hle : bill (realized i) ≤ bill q := (h i).2 q hq
  rw [hbill, hbill] at hle
  exact hle

/-- A2 said of what is kept gives A2 said of protocols, for some choice of a protocol that keeps
each realized configuration. -/
theorem A2_of_what_is_kept_gives_A2_of_protocols_that_keep_it
    (hbill : ∀ p, bill p = cost (kept p)) (realizedK : ι → K)
    (h : A2Selection (Interface := ι) (Configuration := fun _ => K)
      (fun i k => ∃ p : P, kept p = k ∧ adm i p) (fun _ k => cost k) realizedK) :
    ∃ realized : ι → P, (∀ i, kept (realized i) = realizedK i) ∧
      A2Selection (Interface := ι) (Configuration := fun _ => P) adm (fun _ p => bill p)
        realized := by
  refine ⟨fun i => Classical.choose (h i).1, fun i => (Classical.choose_spec (h i).1).1,
    fun i => ⟨(Classical.choose_spec (h i).1).2, fun q hq => ?_⟩⟩
  have hle : cost (realizedK i) ≤ cost (kept q) := (h i).2 (kept q) ⟨q, rfl, hq⟩
  show bill (Classical.choose (h i).1) ≤ bill q
  rw [hbill, hbill, (Classical.choose_spec (h i).1).1]
  exact hle

/-- The unique minimum said of what is kept holds exactly when, at every interface, some admissible
protocol is cheapest and every cheapest admissible protocol keeps what it keeps. -/
theorem the_unique_minimum_of_what_is_kept_says_the_cheapest_protocols_keep_the_same
    (hbill : ∀ p, bill p = cost (kept p)) :
    APFB07b.BWUniqueMinimum (Interface := ι) (Configuration := fun _ => K)
        (fun i k => ∃ p : P, kept p = k ∧ adm i p) (fun _ k => cost k) ↔
      ∀ i, ∃ p : P, APFB07b.IsMinimum (adm i) bill p ∧
        ∀ q : P, APFB07b.IsMinimum (adm i) bill q → kept q = kept p := by
  constructor
  · intro h i
    obtain ⟨G, ⟨⟨p, hpG, hp⟩, hGmin⟩, hGuniq⟩ := h i
    have hpmin : APFB07b.IsMinimum (adm i) bill p := by
      refine ⟨hp, fun q hq => ?_⟩
      have hle : cost G ≤ cost (kept q) := hGmin (kept q) ⟨q, rfl, hq⟩
      rw [hbill, hbill, hpG]
      exact hle
    refine ⟨p, hpmin, fun q hq => ?_⟩
    have hqmin : APFB07b.IsMinimum (fun k => ∃ p : P, kept p = k ∧ adm i p) (fun k => cost k)
        (kept q) := by
      refine ⟨⟨q, rfl, hq.1⟩, ?_⟩
      rintro H ⟨r, rfl, hr⟩
      have hle : bill q ≤ bill r := hq.2 r hr
      rw [hbill, hbill] at hle
      exact hle
    rw [hGuniq (kept q) hqmin, hpG]
  · intro h i
    obtain ⟨p, hpmin, hpuniq⟩ := h i
    refine ⟨kept p, ⟨⟨p, rfl, hpmin.1⟩, ?_⟩, ?_⟩
    · rintro H ⟨r, rfl, hr⟩
      have hle : bill p ≤ bill r := hpmin.2 r hr
      rw [hbill, hbill] at hle
      exact hle
    · rintro H ⟨⟨r, rfl, hr⟩, hmin⟩
      refine hpuniq r ⟨hr, fun q hq => ?_⟩
      have hle : cost (kept r) ≤ cost (kept q) := hmin (kept q) ⟨q, rfl, hq⟩
      rw [hbill, hbill]
      exact hle

end

end APFB07a
