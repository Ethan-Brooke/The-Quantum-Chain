/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFB07b_the_guard_on_B07b_as_a_definition_node
title: The guarded form of B07b written as a definition node is the form the inputs file names; with the guard always true it is the present declared form; the present form gives it for any guard; a narrower guard asks less; and it holds in the one-place world at a mark's own place
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. As the header of Def_APF_B07b_DeclaredInput_r2_proposed lists. This seat's
 Thm_APFPaper6_the_mark_world_meets_the_forms_on_file_for_the_rest_of_B06 (pass 87): the statements
 and proofs of where_two_sides_can_be_gained_the_declared_form_of_B07b_fails and
 at_a_marks_own_place_the_guarded_form_of_B07b_holds.
status: PROVED. The first four have no hypothesis beyond what they state. The last is of SUPPLIED
 data, at the binding of pass 87, which is NOT the source's.
consumes_inputs: none in a declared form.
statement:
 - (the_definition_node_is_the_form_the_inputs_file_names) BWUniqueMinimumUnderGuard is the pull-back
   seat's BWUniqueMinimumWhere, the same statement.
 - (with_the_guard_always_true_it_is_the_present_declared_form)
 - (the_present_declared_form_gives_it_for_any_guard)
 - (a_narrower_guard_asks_less)
 - (under_it_an_interface_with_two_minima_is_not_under_the_guard)
 - (at_a_marks_own_place_the_definition_node_holds) in the one-place world, with the guard "the
   number is wholly on one heading of the mark".
not claimed: what the guard is physically; that any interface of the source is under it; that the
 binding of pass 87 is the source's. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APF_B07b_DeclaredInput_r2_proposed
import Theorems.Thm_APFPaper6_the_mark_world_meets_the_forms_on_file_for_the_rest_of_B06

set_option autoImplicit false

namespace APFB07b

section

variable {Interface : Type*} {Configuration : Interface → Type*}

/-- The definition node is the form the inputs file names. -/
theorem the_definition_node_is_the_form_the_inputs_file_names (generic : Interface → Prop)
    (originalAdmissible : (i : Interface) → Configuration i → Prop)
    (totalCost : (i : Interface) → Configuration i → ℝ) :
    BWUniqueMinimumUnderGuard generic originalAdmissible totalCost ↔
      BWUniqueMinimumWhere generic originalAdmissible totalCost :=
  Iff.rfl

/-- With the guard always true it is the present declared form. -/
theorem with_the_guard_always_true_it_is_the_present_declared_form
    (originalAdmissible : (i : Interface) → Configuration i → Prop)
    (totalCost : (i : Interface) → Configuration i → ℝ) :
    BWUniqueMinimumUnderGuard (fun _ => True) originalAdmissible totalCost ↔
      BWUniqueMinimum originalAdmissible totalCost :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩

/-- The present declared form gives it for any guard. -/
theorem the_present_declared_form_gives_it_for_any_guard (generic : Interface → Prop)
    (originalAdmissible : (i : Interface) → Configuration i → Prop)
    (totalCost : (i : Interface) → Configuration i → ℝ)
    (h : BWUniqueMinimum originalAdmissible totalCost) :
    BWUniqueMinimumUnderGuard generic originalAdmissible totalCost :=
  fun i _ => h i

/-- A narrower guard asks less. -/
theorem a_narrower_guard_asks_less (generic narrower : Interface → Prop)
    (originalAdmissible : (i : Interface) → Configuration i → Prop)
    (totalCost : (i : Interface) → Configuration i → ℝ) (hn : ∀ i, narrower i → generic i)
    (h : BWUniqueMinimumUnderGuard generic originalAdmissible totalCost) :
    BWUniqueMinimumUnderGuard narrower originalAdmissible totalCost :=
  fun i hi => h i (hn i hi)

/-- Under it, an interface with two different minima is not under the guard. -/
theorem under_it_an_interface_with_two_minima_is_not_under_the_guard (generic : Interface → Prop)
    (originalAdmissible : (i : Interface) → Configuration i → Prop)
    (totalCost : (i : Interface) → Configuration i → ℝ)
    (h : BWUniqueMinimumUnderGuard generic originalAdmissible totalCost) (i : Interface)
    (G1 G2 : Configuration i) (h1 : IsMinimum (originalAdmissible i) (totalCost i) G1)
    (h2 : IsMinimum (originalAdmissible i) (totalCost i) G2) (hne : G1 ≠ G2) : ¬ generic i := by
  intro hg
  obtain ⟨G, _, huniq⟩ := h i hg
  exact hne ((huniq G1 h1).trans (huniq G2 h2).symm)

end

end APFB07b

namespace APFPaper6.MarkWorld
open APFPaper6.TurnRule3

/-- In the one-place world the definition node holds with the guard "the number is wholly on one
heading of the mark", at the binding of pass 87. -/
theorem at_a_marks_own_place_the_definition_node_holds :
    APFB07b.BWUniqueMinimumUnderGuard (Interface := Fin 3 × St)
      (Configuration := fun i => APFB01.PhysicalState (InClass i.1))
      (fun i => ∃ s : Bool, SideOpen s i.2.2 ∧ ¬ SideOpen (!s) i.2.2) gainable
      (fun _ _ => (1 : ℝ)) :=
  at_a_marks_own_place_the_guarded_form_of_B07b_holds

end APFPaper6.MarkWorld
