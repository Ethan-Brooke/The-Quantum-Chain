/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed,
 not released)
name: APFMark_in_a_book_of_records_a_state_is_reached_by_local_steps_exactly_when_the_joint_records_agree_and_two_interfaces_cost_more_together_exactly_when_some_state_is_beyond_local_recovery
title: In a book of records a state is reached by local steps exactly when the joint records agree; with no joint record, or with one interface, every state is reached from every state; and two interfaces cost more together than apart exactly when some state is beyond local recovery
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 15:09 Pacific time: "yes, pull in as much as is practiical on this",
 in answer to this seat's question "Shall I start on step 1?". A direction. No ruling. Target T1 of THE ONE
 PLAN, and Sib's addendum of 15:01 on booking.
 The codebank, apf/core.py, check_L_irr (this seat's local copy, sha256
 71011ab3156057304c8a98b92edfd184678bf7f3ca06fe0baed91a22dfa6b111): "Delta > 0 IFF the shared interface
 carries an irreducibly-joint distinction"; "Cross-interface correlations are locally unrecoverable."; and its
 two countermodels, "Additive world (Delta=0): correlations cost zero." with "Fully reversible.", and
 "Single-interface world: observer has global access." with "Fully reversible.".
 The book of three records is the pull-back seat's (Thm_APFPaper5_K1_joint_pair_two_tables, carried in this
 tree byte for byte, sha256 f0957eb5dd11718bbec63d57b872fe7ef3cdcd79fec575e1c5875ac04817e583): its mark, its
 joint rule, its costs 0, 1, 1, 3.
 The count of the residue with both kinds of record is already on file and is not proved again here:
 Thm_APFPaper1_residue_is_a_count (this seat).
consumes_inputs: none. Every statement is about SUPPLIED data: a book of records and this seat's typing of a
 local step. Nothing here is derived from the inputs.
statement: in words.
 1. A step local to one interface changes no joint record, and neither does any run of local steps.
 2. With finitely many interfaces: a state is reached from another by local steps exactly when the two agree
    on every joint record.
 3. With no joint record every state is reached from every state. With one interface no record is joint, so
    the same holds. These are the codebank's two reversible cases.
 4. A state that keeps a joint record is not reached by local steps from one that does not, nor the other
    way. Some state is beyond local recovery exactly when some record is joint.
 5. At one unit a record under the joint rule: the cost of two families together, with the cost of their
    common part, is their two costs and one unit for each record they keep together and neither keeps alone.
    So together never costs less than apart, and costs more exactly when some record needs both.
 6. When every record is own to some interface, costs add and every state is reached from every state.
    With two interfaces: the two together, with their common part, cost more than apart exactly when some
    state is beyond local recovery. Where every record has a party the common part keeps nothing, and then
    together costs more than apart exactly when some state is beyond local recovery.
 7. In the pull-back seat's book of three records: the third is joint and the other two are own; the costs
    are 1, 1 and 3; the state keeping all three and the state keeping the two own records are not reached
    from one another by local steps; and any two states alike on the third record are.
what this does NOT say: that a step of the world is local; that a recording step never unmakes a joint
 record (it may: see the codebank's own "c CAN be removed GLOBALLY"); that any mark world has a joint record
 (none on file has); anything about B06's clause on irreducibly joint distinctions as the author means it.
 Statement 1 follows at once from the definition of a local step. The force of the whole is in that
 definition, which is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
axioms: see axiom_audit_pass213_the_book_of_records_output.txt.
-/
import Definitions.Def_APFMark_ABookOfRecordsWithPartiesStepsLocalToOneInterfaceAndTheCostUnderTheJointRule
import Theorems.Thm_APFPaper5_K1_joint_pair_two_tables
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFMark.Joint

variable {I R : Type}

/-! ## Local steps and joint records -/

/-- A step local to one interface changes no joint record. -/
theorem a_step_local_to_one_interface_changes_no_joint_record (party : I → R → Prop) (i : I)
    (x y : R → Bool) (h : localStep party i x y) (a : R) (ha : jointRec party a) : y a = x a :=
  h a (ha i)

/-- No run of local steps changes a joint record. -/
theorem no_run_of_local_steps_changes_a_joint_record (party : I → R → Prop) (x y : R → Bool)
    (h : locallyReached party x y) (a : R) (ha : jointRec party a) : y a = x a := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨i, hi⟩ := hstep
    rw [hi a (ha i), ih]

/-- States alike on every joint record are reached from one another by local steps: one step for each
interface, which sets the records own to it. -/
theorem states_alike_on_every_joint_record_are_reached_from_one_another_by_local_steps [Fintype I]
    (party : I → R → Prop) (x y : R → Bool) (h : ∀ a, jointRec party a → y a = x a) :
    locallyReached party x y := by
  classical
  have key : ∀ T : Finset I, locallyReached party x
      (fun a => if ∃ i ∈ T, ownTo party i a then y a else x a) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have e : (fun a => if ∃ i ∈ (∅ : Finset I), ownTo party i a then y a else x a) = x := by
        funext a
        exact if_neg (fun ⟨i, hi, _⟩ => Finset.notMem_empty i hi)
      rw [e]
      exact Relation.ReflTransGen.refl
    | insert i T _ ih =>
      refine Relation.ReflTransGen.tail ih ⟨i, ?_⟩
      intro a ha
      have e : (∃ j ∈ insert i T, ownTo party j a) ↔ (∃ j ∈ T, ownTo party j a) := by
        constructor
        · rintro ⟨j, hj, hja⟩
          rcases Finset.mem_insert.mp hj with hji | hjT
          · exact absurd (hji ▸ hja) ha
          · exact ⟨j, hjT, hja⟩
        · rintro ⟨j, hj, hja⟩
          exact ⟨j, Finset.mem_insert_of_mem hj, hja⟩
      show (if ∃ j ∈ insert i T, ownTo party j a then y a else x a) =
        (if ∃ j ∈ T, ownTo party j a then y a else x a)
      by_cases hc : ∃ j ∈ T, ownTo party j a
      · rw [if_pos hc, if_pos (e.mpr hc)]
      · rw [if_neg hc, if_neg (fun h' => hc (e.mp h'))]
  have hy : (fun a => if ∃ i ∈ (Finset.univ : Finset I), ownTo party i a then y a else x a) = y := by
    funext a
    by_cases hc : ∃ i ∈ (Finset.univ : Finset I), ownTo party i a
    · exact if_pos hc
    · rw [if_neg hc]
      exact (h a (fun i hi => hc ⟨i, Finset.mem_univ i, hi⟩)).symm
  have k := key Finset.univ
  rw [hy] at k
  exact k

/-- A state is reached from another by local steps exactly when the two agree on every joint record. -/
theorem a_state_is_reached_by_local_steps_exactly_when_the_joint_records_agree [Fintype I]
    (party : I → R → Prop) (x y : R → Bool) :
    locallyReached party x y ↔ ∀ a, jointRec party a → y a = x a :=
  ⟨fun h a ha => no_run_of_local_steps_changes_a_joint_record party x y h a ha,
    states_alike_on_every_joint_record_are_reached_from_one_another_by_local_steps party x y⟩

/-! ## The two reversible cases -/

/-- With no joint record, every state is reached from every state by local steps. -/
theorem with_no_joint_record_every_state_is_reached_from_every_state [Fintype I]
    (party : I → R → Prop) (h : ∀ a, ¬ jointRec party a) (x y : R → Bool) :
    locallyReached party x y :=
  states_alike_on_every_joint_record_are_reached_from_one_another_by_local_steps party x y
    (fun a ha => absurd ha (h a))

/-- With one interface no record is joint. -/
theorem with_one_interface_no_record_is_joint [Unique I] (party : I → R → Prop) (a : R) :
    ¬ jointRec party a :=
  fun h => h default (fun j _ => Subsingleton.elim j default)

/-- With one interface every state is reached from every state. -/
theorem with_one_interface_every_state_is_reached_from_every_state [Unique I]
    (party : I → R → Prop) (x y : R → Bool) : locallyReached party x y :=
  with_no_joint_record_every_state_is_reached_from_every_state party
    (with_one_interface_no_record_is_joint party) x y

/-! ## The case that is not reversible -/

/-- A state that keeps a joint record is not reached by local steps from one that does not, nor the
other way. -/
theorem a_state_that_keeps_a_joint_record_and_one_that_does_not_are_not_reached_from_one_another
    (party : I → R → Prop) (a : R) (ha : jointRec party a) (x y : R → Bool) (hx : x a = false)
    (hy : y a = true) : ¬ locallyReached party x y ∧ ¬ locallyReached party y x := by
  constructor
  · intro h
    have e := no_run_of_local_steps_changes_a_joint_record party x y h a ha
    rw [hx, hy] at e
    exact Bool.noConfusion e
  · intro h
    have e := no_run_of_local_steps_changes_a_joint_record party y x h a ha
    rw [hx, hy] at e
    exact Bool.noConfusion e

/-- Some state is beyond local recovery exactly when some record is joint. -/
theorem some_state_is_beyond_local_recovery_exactly_when_some_record_is_joint [Fintype I]
    (party : I → R → Prop) :
    (∃ x y : R → Bool, ¬ locallyReached party x y) ↔ ∃ a, jointRec party a := by
  constructor
  · rintro ⟨x, y, hxy⟩
    by_contra hno
    exact hxy (with_no_joint_record_every_state_is_reached_from_every_state party
      (fun a ha => hno ⟨a, ha⟩) x y)
  · rintro ⟨a, ha⟩
    exact ⟨fun _ => false, fun _ => true,
      (a_state_that_keeps_a_joint_record_and_one_that_does_not_are_not_reached_from_one_another
        party a ha (fun _ => false) (fun _ => true) rfl rfl).1⟩

/-! ## The cost under the joint rule -/

/-- What two families keep together is what each keeps and what they need together. -/
theorem what_two_families_keep_together_is_what_each_keeps_and_what_they_need_together [Fintype R]
    [DecidableEq R] (party : I → R → Prop) (S T : Set I) :
    keptUnder party (S ∪ T) = (keptUnder party S ∪ keptUnder party T) ∪ needBoth party S T := by
  classical
  ext a
  simp only [keptUnder, needBoth, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_cases hS : ∀ i, party i a → i ∈ S
    · exact Or.inl (Or.inl hS)
    · by_cases hT : ∀ i, party i a → i ∈ T
      · exact Or.inl (Or.inr hT)
      · exact Or.inr ⟨h, hS, hT⟩
  · rintro ((hS | hT) | ⟨h, _, _⟩)
    · exact fun i hi => Or.inl (hS i hi)
    · exact fun i hi => Or.inr (hT i hi)
    · exact h

/-- What each of two families keeps is apart from what they need together. -/
theorem what_each_of_two_families_keeps_is_apart_from_what_they_need_together [Fintype R]
    [DecidableEq R] (party : I → R → Prop) (S T : Set I) :
    Disjoint (keptUnder party S ∪ keptUnder party T) (needBoth party S T) := by
  classical
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [keptUnder, needBoth, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and] at ha hb
  rcases ha with hS | hT
  · exact hb.2.1 hS
  · exact hb.2.2 hT

/-- What two families both keep is what their common part keeps. -/
theorem what_two_families_both_keep_is_what_their_common_part_keeps [Fintype R]
    [DecidableEq R] (party : I → R → Prop) (S T : Set I) :
    keptUnder party S ∩ keptUnder party T = keptUnder party (S ∩ T) := by
  classical
  ext a
  simp only [keptUnder, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hS, hT⟩ i hi
    exact ⟨hS i hi, hT i hi⟩
  · intro h
    exact ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩

/-- The cost of two families together, with the cost of their common part, is their two costs and one
unit for each record they keep together and neither keeps alone. -/
theorem the_cost_of_two_families_together_is_their_two_costs_less_their_common_part_and_one_unit_for_each_record_that_needs_both
    [Fintype R] (party : I → R → Prop) (S T : Set I) :
    jointCost party (S ∪ T) + jointCost party (S ∩ T) =
      jointCost party S + jointCost party T + (needBoth party S T).card := by
  classical
  unfold jointCost
  rw [what_two_families_keep_together_is_what_each_keeps_and_what_they_need_together,
    Finset.card_union_of_disjoint
      (what_each_of_two_families_keeps_is_apart_from_what_they_need_together party S T),
    ← what_two_families_both_keep_is_what_their_common_part_keeps]
  have e := Finset.card_union_add_card_inter (keptUnder party S) (keptUnder party T)
  omega

/-- Two families together never cost less than apart. -/
theorem two_families_together_never_cost_less_than_apart [Fintype R] (party : I → R → Prop)
    (S T : Set I) :
    jointCost party S + jointCost party T ≤ jointCost party (S ∪ T) + jointCost party (S ∩ T) := by
  have e :=
    the_cost_of_two_families_together_is_their_two_costs_less_their_common_part_and_one_unit_for_each_record_that_needs_both
      party S T
  omega

/-- Two families together cost more than apart exactly when some record needs both. -/
theorem two_families_together_cost_more_than_apart_exactly_when_some_record_needs_both [Fintype R]
    (party : I → R → Prop) (S T : Set I) :
    jointCost party S + jointCost party T < jointCost party (S ∪ T) + jointCost party (S ∩ T) ↔
      ∃ a, a ∈ needBoth party S T := by
  have e :=
    the_cost_of_two_families_together_is_their_two_costs_less_their_common_part_and_one_unit_for_each_record_that_needs_both
      party S T
  constructor
  · intro h
    have hpos : 0 < (needBoth party S T).card := by omega
    exact Finset.card_pos.mp hpos
  · rintro ⟨a, ha⟩
    have hpos : 0 < (needBoth party S T).card := Finset.card_pos.mpr ⟨a, ha⟩
    omega

/-- When every record is own to some interface, two families cost together, with their common part,
what they cost apart, and every state is reached from every state by local steps. -/
theorem when_every_record_is_own_to_some_interface_costs_add_and_every_state_is_reached_from_every_state
    [Fintype I] [Fintype R] (party : I → R → Prop) (h : ∀ a, ∃ i, ownTo party i a) :
    (∀ S T : Set I,
        jointCost party (S ∪ T) + jointCost party (S ∩ T) = jointCost party S + jointCost party T) ∧
      ∀ x y : R → Bool, locallyReached party x y := by
  classical
  refine ⟨?_, ?_⟩
  · intro S T
    have e :=
      the_cost_of_two_families_together_is_their_two_costs_less_their_common_part_and_one_unit_for_each_record_that_needs_both
        party S T
    have hempty : needBoth party S T = ∅ := by
      refine Finset.eq_empty_of_forall_notMem ?_
      intro a ha
      simp only [needBoth, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨i0, hi0⟩ := h a
      obtain ⟨hall, hS, hT⟩ := ha
      by_cases hp : party i0 a
      · rcases hall i0 hp with h1 | h1
        · exact hS (fun i hi => (hi0 i hi) ▸ h1)
        · exact hT (fun i hi => (hi0 i hi) ▸ h1)
      · exact hS (fun i hi => absurd ((hi0 i hi) ▸ hi) hp)
    rw [hempty, Finset.card_empty] at e
    omega
  · intro x y
    exact with_no_joint_record_every_state_is_reached_from_every_state party
      (fun a ha => by
        obtain ⟨i0, hi0⟩ := h a
        exact ha i0 hi0) x y

/-! ## Two interfaces -/

/-- With two interfaces a record needs both exactly when it is joint. -/
theorem with_two_interfaces_a_record_needs_both_exactly_when_it_is_joint [Fintype R]
    (party : I → R → Prop) (i j : I) (hall : ∀ k, k = i ∨ k = j) (a : R) :
    a ∈ needBoth party {i} {j} ↔ jointRec party a := by
  classical
  simp only [needBoth, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, hi, hj⟩ k
    rcases hall k with hk | hk
    · rw [hk]
      exact hi
    · rw [hk]
      exact hj
  · intro h
    exact ⟨fun k _ => hall k, h i, h j⟩

/-- With two interfaces: the two together, with their common part, cost more than apart exactly when
some state is beyond local recovery. -/
theorem with_two_interfaces_the_two_together_cost_more_than_apart_exactly_when_some_state_is_beyond_local_recovery
    [Fintype I] [Fintype R] (party : I → R → Prop) (i j : I) (hall : ∀ k, k = i ∨ k = j) :
    jointCost party {i} + jointCost party {j} <
        jointCost party ({i} ∪ {j}) + jointCost party ({i} ∩ {j}) ↔
      ∃ x y : R → Bool, ¬ locallyReached party x y := by
  rw [two_families_together_cost_more_than_apart_exactly_when_some_record_needs_both,
    some_state_is_beyond_local_recovery_exactly_when_some_record_is_joint]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, (with_two_interfaces_a_record_needs_both_exactly_when_it_is_joint party i j hall a).mp ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, (with_two_interfaces_a_record_needs_both_exactly_when_it_is_joint party i j hall a).mpr ha⟩

/-- With two interfaces and a party to every record, the common part of the two keeps nothing, so:
the two together cost more than apart exactly when some state is beyond local recovery. -/
theorem with_two_interfaces_and_a_party_to_every_record_together_costs_more_than_apart_exactly_when_some_state_is_beyond_local_recovery
    [Fintype I] [Fintype R] (party : I → R → Prop) (i j : I) (hij : i ≠ j)
    (hall : ∀ k, k = i ∨ k = j) (hp : ∀ a, ∃ k, party k a) :
    jointCost party {i} + jointCost party {j} < jointCost party ({i} ∪ {j}) ↔
      ∃ x y : R → Bool, ¬ locallyReached party x y := by
  classical
  have h0 : jointCost party ({i} ∩ {j}) = 0 := by
    unfold jointCost
    rw [Finset.card_eq_zero]
    refine Finset.eq_empty_of_forall_notMem ?_
    intro a ha
    simp only [keptUnder, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨k, hk⟩ := hp a
    have h1 : k = i := (ha k hk).1
    have h2 : k = j := (ha k hk).2
    exact hij (h1.symm.trans h2)
  have e :=
    with_two_interfaces_the_two_together_cost_more_than_apart_exactly_when_some_state_is_beyond_local_recovery
      party i j hall
  rw [h0, Nat.add_zero] at e
  exact e

/-! ## The pull-back seat's book of three records -/

/-- In the book of three records the third is joint and the other two are own. -/
theorem in_the_book_of_three_records_the_third_is_joint_and_the_other_two_are_own :
    jointRec (fun (i : Fin 2) (a : Fin 3) => APFPaper5.K1.JointPair.mark i a = true) 2 ∧
      ownTo (fun (i : Fin 2) (a : Fin 3) => APFPaper5.K1.JointPair.mark i a = true) 0 0 ∧
      ownTo (fun (i : Fin 2) (a : Fin 3) => APFPaper5.K1.JointPair.mark i a = true) 1 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h
    fin_cases i
    · exact absurd (h 1 (by decide)) (by decide)
    · exact absurd (h 0 (by decide)) (by decide)
  · intro j hj
    fin_cases j
    · rfl
    · exact absurd hj (by decide)
  · intro j hj
    fin_cases j
    · exact absurd hj (by decide)
    · rfl

/-- In the book of three records the costs are 1, 1 and 3, and the two interfaces have no common part
that keeps a record. -/
theorem in_the_book_of_three_records_each_interface_costs_one_and_the_two_together_cost_three :
    jointCost (fun (i : Fin 2) (a : Fin 3) => APFPaper5.K1.JointPair.mark i a = true) {0} = 1 ∧
      jointCost (fun (i : Fin 2) (a : Fin 3) => APFPaper5.K1.JointPair.mark i a = true) {1} = 1 ∧
      jointCost (fun (i : Fin 2) (a : Fin 3) => APFPaper5.K1.JointPair.mark i a = true)
        ({0} ∪ {1}) = 3 ∧
      jointCost (fun (i : Fin 2) (a : Fin 3) => APFPaper5.K1.JointPair.mark i a = true)
        ({0} ∩ {1}) = 0 := by
  classical
  have h0 : ∀ a : Fin 3, (∀ i : Fin 2, APFPaper5.K1.JointPair.mark i a = true → i = 0) ↔ a = 0 := by
    decide
  have h1 : ∀ a : Fin 3, (∀ i : Fin 2, APFPaper5.K1.JointPair.mark i a = true → i = 1) ↔ a = 1 := by
    decide
  have hu : ∀ a : Fin 3, ∀ i : Fin 2, APFPaper5.K1.JointPair.mark i a = true → (i = 0 ∨ i = 1) := by
    decide
  have hn : ∀ a : Fin 3,
      ¬ ∀ i : Fin 2, APFPaper5.K1.JointPair.mark i a = true → (i = 0 ∧ i = 1) := by
    decide
  have k0 : keptUnder (fun (i : Fin 2) (a : Fin 3) => APFPaper5.K1.JointPair.mark i a = true) {0} =
      {0} := by
    ext a
    simp only [keptUnder, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact h0 a
  have k1 : keptUnder (fun (i : Fin 2) (a : Fin 3) => APFPaper5.K1.JointPair.mark i a = true) {1} =
      {1} := by
    ext a
    simp only [keptUnder, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact h1 a
  have ku : keptUnder (fun (i : Fin 2) (a : Fin 3) => APFPaper5.K1.JointPair.mark i a = true)
      ({0} ∪ {1}) = Finset.univ := by
    ext a
    simp only [keptUnder, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_of_true (hu a) trivial
  have kn : keptUnder (fun (i : Fin 2) (a : Fin 3) => APFPaper5.K1.JointPair.mark i a = true)
      ({0} ∩ {1}) = ∅ := by
    ext a
    simp only [keptUnder, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_of_false (hn a) (Finset.notMem_empty a)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold jointCost
    rw [k0]
    rfl
  · unfold jointCost
    rw [k1]
    rfl
  · unfold jointCost
    rw [ku]
    rfl
  · unfold jointCost
    rw [kn]
    rfl

/-- In the book of three records: the state that keeps all three and the state that keeps the two own
records are not reached from one another by local steps, and any two states alike on the third record
are. -/
theorem in_the_book_of_three_records_the_joint_record_is_beyond_local_recovery_and_the_own_records_are_not :
    (¬ locallyReached (fun (i : Fin 2) (a : Fin 3) => APFPaper5.K1.JointPair.mark i a = true)
        (fun _ => true) (fun a => decide (a ≠ 2))) ∧
      (¬ locallyReached (fun (i : Fin 2) (a : Fin 3) => APFPaper5.K1.JointPair.mark i a = true)
        (fun a => decide (a ≠ 2)) (fun _ => true)) ∧
      ∀ x y : Fin 3 → Bool, y 2 = x 2 →
        locallyReached (fun (i : Fin 2) (a : Fin 3) => APFPaper5.K1.JointPair.mark i a = true) x y := by
  have hj := in_the_book_of_three_records_the_third_is_joint_and_the_other_two_are_own
  have hpair :=
    a_state_that_keeps_a_joint_record_and_one_that_does_not_are_not_reached_from_one_another
      (fun (i : Fin 2) (a : Fin 3) => APFPaper5.K1.JointPair.mark i a = true) 2 hj.1
      (fun a => decide (a ≠ 2)) (fun _ => true) (by decide) rfl
  refine ⟨hpair.2, hpair.1, ?_⟩
  intro x y hxy
  refine states_alike_on_every_joint_record_are_reached_from_one_another_by_local_steps _ x y ?_
  intro a ha
  fin_cases a
  · exact absurd hj.2.1 (ha 0)
  · exact absurd hj.2.2 (ha 1)
  · exact hxy

/-- In the book of three records the two interfaces cost more together than apart, and some state is
beyond local recovery. -/
theorem in_the_book_of_three_records_together_costs_more_than_apart_and_some_state_is_beyond_local_recovery :
    jointCost (fun (i : Fin 2) (a : Fin 3) => APFPaper5.K1.JointPair.mark i a = true) {0} +
        jointCost (fun (i : Fin 2) (a : Fin 3) => APFPaper5.K1.JointPair.mark i a = true) {1} <
      jointCost (fun (i : Fin 2) (a : Fin 3) => APFPaper5.K1.JointPair.mark i a = true)
        ({0} ∪ {1}) ∧
    ∃ x y : Fin 3 → Bool,
      ¬ locallyReached (fun (i : Fin 2) (a : Fin 3) => APFPaper5.K1.JointPair.mark i a = true) x y := by
  have hc := in_the_book_of_three_records_each_interface_costs_one_and_the_two_together_cost_three
  refine ⟨?_, _, _,
    in_the_book_of_three_records_the_joint_record_is_beyond_local_recovery_and_the_own_records_are_not.1⟩
  rw [hc.1, hc.2.1, hc.2.2.1]
  decide

end APFMark.Joint
