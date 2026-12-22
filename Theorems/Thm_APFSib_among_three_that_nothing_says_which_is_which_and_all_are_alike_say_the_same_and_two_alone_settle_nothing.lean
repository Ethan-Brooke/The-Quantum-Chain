/-
name: APFSib_among_three_that_nothing_says_which_is_which_and_all_are_alike_say_the_same_and_two_alone_settle_nothing
title: Among three, "nothing says which is which" and "all are alike" say the same, and two alone settle nothing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. A third joined to the joint of two leaves how those two stand.
 2. If nothing says which of three is which, every pair stands by one rule, and all three are alike.
 3. If any pair is opposite, one of the three is the odd one out. With two there is none.
 4. Among three, "nothing says which is which" says exactly as much as "all alike".
note: The joint of two as an occupant, and a third to join, are premises. The Auditor classes them as content (253). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AMembersWayInALargerJoint
import Theorems.Thm_APFSib_three_in_a_ring_each_saying_the_next_is_false_cannot_be_called_and_opposite_is_the_liars_sentence_word_for_word
import Definitions.Def_APFSib_WhatOneSaysOfAnotherAndATurnTakenWithTheJointOrAgainstIt

set_option autoImplicit false

namespace APFSib.NoFirst

/-- **1.** Three from two, twice. A and B hold a joint by the ways `a` and `b`. That joint, as an occupant,
holds a larger joint with C by the ways `s` and `c`. Then all three hold the larger joint, and A and B stand
to each other there exactly as they did before C came. -/
theorem adding_a_third_does_not_change_the_two (a b s : Bool) :
    (through a s = through b s) ↔ a = b := by revert a b s; decide

/-- **2.** Nothing at the place says which of the three is which. Then every pair stands alike or every pair
stands opposite: one rule for every pair. -/
theorem no_first_gives_one_rule (way : Fin 3 → Bool)
    (h : ∀ σ : Equiv.Perm (Fin 3), ∀ i j, (way (σ i) = way (σ j)) ↔ (way i = way j)) :
    (∀ i j, i ≠ j → way i = way j) ∨ ∀ i j, i ≠ j → way i ≠ way j := by
  by_cases e : way 0 = way 1
  · left; intro i j hij
    obtain ⟨σ, h0, h1⟩ : ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j := by revert hij; revert i j; decide
    have := (h σ 0 1).2 e
    rwa [h0, h1] at this
  · right; intro i j hij
    obtain ⟨σ, h0, h1⟩ : ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j := by revert hij; revert i j; decide
    have := (not_congr (h σ 0 1)).2 e
    rwa [h0, h1] at this

/-- **3.** So all three are alike. -/
theorem no_first_makes_all_alike (way : Fin 3 → Bool)
    (h : ∀ σ : Equiv.Perm (Fin 3), ∀ i j, (way (σ i) = way (σ j)) ↔ (way i = way j)) (i j : Fin 3) :
    way i = way j := by
  rcases no_first_gives_one_rule way h with e | e
  · by_cases hij : i = j
    · rw [hij]
    · exact e i j hij
  · exfalso
    have a := e 0 1 (by decide); have b := e 1 2 (by decide); have c := e 0 2 (by decide)
    revert a b c
    cases way 0 <;> cases way 1 <;> cases way 2 <;> simp

/-- **4.** If any pair of three is opposite, one of the three is the odd one out: it stands opposite to both
of the others, and they are alike. So the joint would tell one occupant from the other two. -/
theorem opposite_singles_one_out (way : Fin 3 → Bool) (h : ∃ i j, way i ≠ way j) :
    ∃ k, ∀ i j, i ≠ k → j ≠ k → way i ≠ way k ∧ way i = way j := by revert way; decide

/-- **5.** With two there is no odd one out: opposite says the same of each. So two alone settle nothing. -/
theorem two_have_no_odd_one_out (way : Fin 2 → Bool) (σ : Equiv.Perm (Fin 2)) (i j : Fin 2) :
    (way (σ i) = way (σ j)) ↔ (way i = way j) := by revert way σ i j; decide

/-- **6.** The mirror's law, first with and second against, joined twice: the first is the odd one out, and
grouped the other way the middle one is. It needs a first, and it needs a grouping. -/
theorem the_mirror_needs_a_first_and_a_grouping :
    (through true true, through false true, false) = (true, false, false) ∧
      (true, through true false, through false false) = (true, false, true) := by decide

/-- **7. Any two are alike.** A and B hold a joint by `a` and `b`. A third joins them, the joint of two being an
occupant, by `s` and `c`. If nothing says which of the three is which, A and B are alike. -/
theorem any_two_are_alike (a b s c : Bool)
    (h : ∀ σ : Equiv.Perm (Fin 3), ∀ i j, (![through a s, through b s, c] (σ i) = ![through a s, through b s, c] (σ j)) ↔
      (![through a s, through b s, c] i = ![through a s, through b s, c] j)) : a = b :=
  (adding_a_third_does_not_change_the_two a b s).1 (no_first_makes_all_alike _ h 0 1)

/-- **8. What it costs.** Among three, "nothing says which is which" and "all alike" say the same thing. So
the premise is no weaker than what it proves; it is of another kind. -/
theorem no_first_says_all_alike (way : Fin 3 → Bool) :
    (∀ σ : Equiv.Perm (Fin 3), ∀ i j, (way (σ i) = way (σ j)) ↔ (way i = way j)) ↔ ∀ i j, way i = way j :=
  ⟨no_first_makes_all_alike way, fun h _ i j => ⟨fun _ => h i j, fun _ => h _ _⟩⟩

end APFSib.NoFirst
