/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed,
 not released)
name: APFMark_the_codebanks_table_for_irreversibility_its_five_checks_and_its_additive_table_and_what_the_check_computes_and_what_it_only_says
title: The codebank's table for irreversibility: its five checks hold of the table as copied, its additive table has no residue, and each table is a count of records under the joint rule
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 15:09 Pacific time: "yes, pull in as much as is practiical on this",
 in answer to this seat's question "Shall I start on step 1?". A direction. No ruling.
 The codebank, apf/core.py, check_L_irr (this seat's local copy, sha256
 71011ab3156057304c8a98b92edfd184678bf7f3ca06fe0baed91a22dfa6b111). Its checks are headed "CHECK 1:
 Monotonicity (L3) holds at BOTH interfaces", "CHECK 2: Superadditivity (occupancy input: Delta>0)",
 "CHECK 3: ALL subsets globally admissible", "CHECK 4: Cross-interface correlation is locally unrecoverable",
 "CHECK 5: Capacity saturation forces irreversibility", "COUNTERMODEL 1: Additive world (Delta=0) => fully
 reversible" and "COUNTERMODEL 2: Single-interface world => fully reversible".
consumes_inputs: none. The table is SUPPLIED data, copied from the codebank.
statement: in words.
 1. Check 1: at both interfaces a larger family never costs less.
 2. Check 2: at the system's interface s and c cost 3 more together than apart, and at the environment's e
    and c do; at each interface s and e cost 1 more. The cost of c alone is not what c adds to s.
 3. Check 3: every one of the eight families is at or under the capacity at both interfaces.
 4. Check 4, as far as the codebank computes it: c adds 8 to the family of s and e at each interface.
 5. Check 5: the whole family costs exactly the capacity at both interfaces.
 6. Countermodel 1: in the additive table every family costs the sum of its members' costs.
 7. Each table is a count: one unit for each record of a book under the joint rule. At the system's
    interface 4, 2 and 3 records that s, e and c keep alone, 1, 3 and 1 that the pairs keep together, and 1
    that only all three keep; at the environment's 2, 4 and 3, then 1, 1 and 3, then 1.
what the codebank's check computes and what it only says: checks 1, 2, 3 and 5 are computed. Check 4
 computes that c costs something at both interfaces; that no step at one interface can free it is said in a
 comment and is not computed. Countermodel 1 computes that the residue is nought; that the world is then
 reversible is said in a comment. Countermodel 2 is the line "_single_interface = True" and a check of
 that value. The typed statements of those three points are in the companion file on a book of records,
 under this seat's typing of a local step.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
axioms: see axiom_audit_pass213_the_codebanks_table_output.txt.
-/
import Definitions.Def_APFMark_TheCodebanksTableOfThreeDistinctionsAtTwoInterfaces

set_option autoImplicit false

namespace APFMark.Joint.CodebankTable

/-- Check 1: at both interfaces a larger family never costs less. -/
theorem at_both_interfaces_a_larger_family_never_costs_less :
    ∀ s e c s' e' c' : Bool, (s = true → s' = true) → (e = true → e' = true) →
      (c = true → c' = true) →
      costS s e c ≤ costS s' e' c' ∧ costE s e c ≤ costE s' e' c' := by
  decide

/-- Check 2: at the system's interface s and c cost 3 more together than apart. -/
theorem at_the_systems_interface_s_and_c_cost_three_more_together_than_apart :
    costS true false true = costS true false false + costS false false true + 3 := by
  decide

/-- Check 2: at the environment's interface e and c cost 3 more together than apart. -/
theorem at_the_environments_interface_e_and_c_cost_three_more_together_than_apart :
    costE false true true = costE false true false + costE false false true + 3 := by
  decide

/-- At each interface s and e cost 1 more together than apart. -/
theorem at_each_interface_s_and_e_cost_one_more_together_than_apart :
    costS true true false = costS true false false + costS false true false + 1 ∧
      costE true true false = costE true false false + costE false true false + 1 := by
  decide

/-- Check 2: the cost of c alone is not what c adds to s. -/
theorem at_the_systems_interface_the_cost_of_c_alone_is_not_what_c_adds_to_s :
    costS false false true = 3 ∧ costS true false true - costS true false false = 6 := by
  decide

/-- Check 3: every family is at or under the capacity at both interfaces. -/
theorem every_family_is_at_or_under_the_capacity_at_both_interfaces :
    ∀ s e c : Bool, costS s e c ≤ capacity ∧ costE s e c ≤ capacity := by
  decide

/-- Check 4, as far as it is computed: c adds 8 to the family of s and e at each interface. -/
theorem c_adds_eight_to_the_family_of_s_and_e_at_each_interface :
    costS true true true = costS true true false + 8 ∧
      costE true true true = costE true true false + 8 := by
  decide

/-- Check 5: the whole family costs exactly the capacity at both interfaces. -/
theorem the_whole_family_costs_exactly_the_capacity_at_both_interfaces :
    costS true true true = capacity ∧ costE true true true = capacity := by
  decide

/-- Countermodel 1: in the additive table every family costs the sum of its members' costs. -/
theorem in_the_additive_table_every_family_costs_the_sum_of_its_members :
    ∀ s e c : Bool, costAdd s e c =
      (if s = true then 4 else 0) + (if e = true then 2 else 0) + (if c = true then 3 else 0) := by
  decide

/-- Countermodel 1: in the additive table s and c cost together what they cost apart. -/
theorem in_the_additive_table_s_and_c_cost_together_what_they_cost_apart :
    costAdd true false true = costAdd true false false + costAdd false false true := by
  decide

/-- The additive table and the system's table agree on each distinction alone. -/
theorem the_additive_table_and_the_systems_table_agree_on_each_distinction_alone :
    costAdd true false false = costS true false false ∧
      costAdd false true false = costS false true false ∧
      costAdd false false true = costS false false true := by
  decide

/-- The system's table is a count: one unit for each record of a book under the joint rule, with 4, 2
and 3 records that s, e and c keep alone, 1, 3 and 1 that the pairs keep together, and 1 that only all
three keep. -/
theorem the_systems_table_is_a_count_of_records_under_the_joint_rule :
    ∀ s e c : Bool, costS s e c =
      (if s = true then 4 else 0) + (if e = true then 2 else 0) + (if c = true then 3 else 0) +
        (if s = true ∧ e = true then 1 else 0) + (if s = true ∧ c = true then 3 else 0) +
        (if e = true ∧ c = true then 1 else 0) + (if s = true ∧ e = true ∧ c = true then 1 else 0) := by
  decide

/-- The environment's table is a count in the same way: 2, 4 and 3 alone, 1, 1 and 3 for the pairs, and
1 for all three. -/
theorem the_environments_table_is_a_count_of_records_under_the_joint_rule :
    ∀ s e c : Bool, costE s e c =
      (if s = true then 2 else 0) + (if e = true then 4 else 0) + (if c = true then 3 else 0) +
        (if s = true ∧ e = true then 1 else 0) + (if s = true ∧ c = true then 1 else 0) +
        (if e = true ∧ c = true then 3 else 0) + (if s = true ∧ e = true ∧ c = true then 1 else 0) := by
  decide

end APFMark.Joint.CodebankTable
