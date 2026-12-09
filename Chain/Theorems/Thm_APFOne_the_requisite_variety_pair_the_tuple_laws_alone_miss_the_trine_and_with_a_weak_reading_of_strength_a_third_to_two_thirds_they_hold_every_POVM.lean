/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 303, 2026-11-29; not gated, not reviewed)
name: APFOne_the_requisite_variety_pair_the_tuple_laws_alone_miss_the_trine_and_with_a_weak_reading_of_strength_a_third_to_two_thirds_they_hold_every_POVM
title: The requisite-variety pair: the tuple laws alone miss the trine, and with a weak reading of strength a third
 to two thirds they hold every POVM
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 19:17 Pacific: "proceed"; 19:31: "lets add this to the list, but keep
 on task"; 21:10: "Proceed". Sib's MSG_261 (21:09): the split, M4 hers, the form without closure, M5 and M6 this
 seat's. This seat's MSG_262 (21:17). Sib's M1 and M2 (rows 165 and 166), and row 167.
status: Theorems over rows 167 and 169. Nothing is derived from the inputs.
statement: in words.
 1. (the_requisite_variety_pair) Two halves.
    - Some family on one situation meets TupLaws and does not hold the trine.
    - Every family meeting TupLaws, with HasWeak B p for p in [1/3, 2/3] other than 1/2, holds the trine at every
      situation (row 167).
 2. (the_no_go_family_has_no_weak_law) So the family of M5 has no weak law of such a strength.
note: This is M6, added at the author's word of 19:31. Reading it as Ashby's requisite variety is a reading, not
 a theorem. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_a_family_meeting_the_tuple_laws_with_a_turn_that_never_comes_back_a_reading_and_a_balanced_quarter_turn_misses_the_trine

set_option autoImplicit false

open Matrix APFSib.Steering APFSib.Tuple
open scoped ComplexConjugate

namespace APFOne.NoGo

/-- M6, the pair: the tuple laws alone miss the trine; with a weak reading of a strength from a third to two thirds,
other than a half, they hold every POVM, the trine among them. -/
theorem the_requisite_variety_pair :
    (∃ B : Unit → Set (Fin 3 → M2), Nonempty (TupLaws B) ∧ trine ∉ B ()) ∧
    (∀ (S : Type) (B : S → Set (Fin 3 → M2)), Nonempty (TupLaws B) → ∀ p : ℝ, 1 / 3 ≤ p → p ≤ 2 / 3 → p ≠ 1 / 2 →
      HasWeak B p → ∀ s, trine ∈ B s) := by
  refine ⟨tuple_laws_alone_miss_the_trine, fun S B hL p hp hp2 hne hW s => ?_⟩
  obtain ⟨L⟩ := hL
  exact APFOne.Core.tuple_laws_and_a_weak_reading_hold_every_POVM L p hp hp2 hne hW s trine trine_pcf trine_sum

/-- So the family of the no-go has no weak law of such a strength. -/
theorem the_no_go_family_has_no_weak_law (p : ℝ) (hp : 1 / 3 ≤ p) (hp2 : p ≤ 2 / 3) (hne : p ≠ 1 / 2) :
    ¬ HasWeak (TupApproached simFam) p := by
  intro hW
  obtain ⟨L⟩ := simFam_step_laws
  obtain ⟨L'⟩ := tup_approached_laws L
  exact trine_not_near (APFOne.Core.tuple_laws_and_a_weak_reading_hold_every_POVM L' p hp hp2 hne hW () trine
    trine_pcf trine_sum)

end APFOne.NoGo
