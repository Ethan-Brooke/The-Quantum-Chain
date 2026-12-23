/-
name: APFAuditor_a_family_drawn_on_one_protocol_has_no_more_members_than_kept_records_and_without_a_tested_member_the_conditions_allow_a_protocol_that_keeps_nothing
title: A family drawn on one protocol has no more members than kept records, and without a tested member the conditions allow a protocol that keeps nothing
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 246, 21 December 2026, Closet auditor/246, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. A bound letter is renamed, as the gate asks. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. familyBound: as many kept records as members, at least.
 2. noTestControl: with no member tested, all the conditions hold and nothing is kept. So "tested" is needed.
note: The control is of the conditions alone, and not a world of B06. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFAuditor_a_protocol_that_draws_exactly_its_family_keeps_exactly_what_the_family_needs_and_the_tested_answer_is_the_kept_set_of_the_parts_own_protocol

set_option autoImplicit false

open APFPaper1.Source APFPaper5.K1

namespace Auditor246

variable {D P R : Type*} [DecidableEq D] {M : P → Set R}
  {A : P → Set R → D → Prop} {Us : P → D → Set R → Prop}
  {test : D → Prop} {S : Finset D} {p : P}

theorem familyBound (one : OneRecordEach M A Us) (h : DrawsExactly M A Us test p S)
    (parts : EveryPartDrawnAlone M A Us test S) (tested : ∀ i ∈ S, test i)
    (K : Finset R) (bill : M p = (↑K : Set R)) : S.card ≤ K.card := by
  choose r hr alone rest using fun i : ↥S => privateOnP one h parts i (tested _ i.property)
  have inj : Function.Injective r := by
    intro i j eq
    by_contra ne
    apply rest j
    rw [← eq]
    apply sourceNeeds_mono M A Us _ (alone i)
    exact Finset.singleton_subset_iff.mpr
      (Finset.mem_image.mpr ⟨i,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩,rfl⟩)
  let f : ↥S → ↥K := fun i => ⟨r i, by have t := hr i; rw [bill] at t; exact t⟩
  have hle := Fintype.card_le_of_injective f (fun _ _ e => inj (congrArg Subtype.val e))
  simpa only [Fintype.card_coe] using hle

/-- A control on the source predicates alone, not an original B06 world. -/
theorem noTestControl :
    let m := fun _ : Unit => (∅ : Set Unit)
    let a := fun (_ : Unit) (_ : Set Unit) (_ : Unit) => True
    let u := fun (_ : Unit) (_ : Unit) (_ : Set Unit) => True
    let t := fun _ : Unit => False
    OneRecordEach m a u ∧ EveryRecordIsDrawn m a u t ∧
    DrawsExactly m a u t () {()} ∧ EveryPartDrawnAlone m a u t {()} ∧
    ¬ ∃ r, r ∈ m () := by
  intro m a u t
  have all : ∀ T : Finset Unit, DrawsExactly m a u t () T := by
    intro T
    exact ⟨fun _ _ => ⟨∅,Set.Subset.rfl,trivial,trivial⟩,fun _ f => f.elim⟩
  refine ⟨⟨fun _ => ∅,fun _ _ => ?_⟩,fun _ _ e => e.elim,all _,fun T _ => ⟨(),all T⟩,?_⟩
  · exact ⟨fun _ => Set.Subset.rfl,fun _ => ⟨∅,Set.Subset.rfl,trivial,trivial⟩⟩
  · rintro ⟨_,e⟩
    exact e.elim

end Auditor246
