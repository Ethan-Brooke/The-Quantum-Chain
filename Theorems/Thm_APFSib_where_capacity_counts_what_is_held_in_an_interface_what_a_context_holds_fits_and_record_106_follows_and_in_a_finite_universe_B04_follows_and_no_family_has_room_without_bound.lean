/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_where_capacity_counts_what_is_held_in_an_interface_what_a_context_holds_fits_and_record_106_follows_and_in_a_finite_universe_B04_follows_and_no_family_has_room_without_bound
title: The author's line as a conditional. Where a context's capacity counts what is held in its interface,
 what it holds fits and record 106 follows; in a finite universe B04 follows too, and no family of contexts
 has room without bound
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 15:52 Pacific: "my line is this: a context is
 really what is in an interface... and that can be any size at all.  so if the universe is finite, this
 should close? if we added that to the inputs this would close?"; and 16:02 Pacific: "proceed", to this
 seat's Next line, to type it as a conditional. Directions; not rulings. Read for it: FOUNDATION_INPUTS
 revision 2026-11-28.1 at its hash: B04's wording and its typed form, which asks only that capacity is not
 below nought; "universe" is nowhere in the file; under B02 (the reading of 14 November) and under B06 (the
 amendment of 16 November) "that a context's list is finite" is listed as not asserted. The builder's ruling
 record of 14 November on fineness across regions. The ruling of 18 November, 15:17 HST, and its tee-up.
 Record 105 (the circle is a named import). Imported: this seat's rows 422 and 426 of today, and the
 builder's row 360 of 4 December.
status: PROVED, as conditionals on two sentences. P1: a context's capacity is the count of what is held in
 its interface, at epsilon each. P2: the universe holds finitely many things, and what a context holds is
 among them. Both are hypotheses of the statements. Neither is in the six inputs and neither is derived
 here. Nothing is said of a world of the six inputs. No definition is added.
statement: in words.
 1. Under P1, every family of what a context holds fits its capacity, at epsilon each.
 2. Under P1, the held rings of a context, each one of what it holds and no two the same, are at most
    capacity over epsilon. This is record 106's ceiling, by row 426.
 3. Under P1, a family on the ring whose rings are each one of what its context holds, no two the same,
    has twice each part of its number at most capacity over epsilon. By row 422.
 4. Under P1, an interface inside another has no more capacity.
 5. Under P1 and P2, every context's capacity is at most the universe's count at epsilon each, and B04's
    typed form holds.
 6. Under P1 and P2, no context has room for more than the universe holds, so no family of contexts has
    room without bound.
 7. So under P1 and P2, where a tally of ways fits its context's room, no context holds the direction of
    one and the universe's count. By the builder's row 360, statement 5.
 8. Control. With a finite universe and no sentence that capacity counts what is held, a context holds
    more than capacity over epsilon.
 9. Control. Under P1 with no finite universe, interfaces of every size give a family of contexts whose
    room has no bound.
note: What it shows. Sentence (b) of this seat's page of 15:34 is P1 said family by family (statement 1).
 It holds by P1 itself; it is not derived from anything else. With P1, the author's ruling of 4 December
 (record 106) follows from rows 422 and 426 (statements 2 and 3). The finite half, P2, adds one bound for
 every context (statement 5) and has a price: it leaves no family whose room has no bound (statement 6),
 which the builder's row 360 names as what holds every direction of the circle (statement 7 against his
 statement 6). P2 alone does not give (b) (statement 8); P1 alone does not pay the price (statement 9).
 WHAT IT DOES NOT SHOW. That P1 or P2 follows from the six inputs or from any ruling. That B04 as worded
 is P1: B04's typed form holds here for any whole-number capacity, so the content of statement 5 is its
 first half. That what a context holds is the whole list of B02: said of the whole list, statement 1 would
 mean capacity shuts out no family at all. That one epsilon a ring is right against the count of held
 states: a ring has four held states and a record fixes two. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_epsilon_link_record_106_follows_where_each_held_ring_is_a_distinction_of_its_context_and_these_fit_its_capacity_together_and_not_from_the_bound_on_what_is_drawn
import Theorems.Thm_APFSib_a_held_ring_is_one_mark_going_round_a_circle_of_four_fixed_by_what_it_reads_now_and_a_knock_on_so_a_familys_held_ways_are_its_rings_one_epsilon_of_capacity_each_under_record_106
import Theorems.Thm_APFPaper5_K1_under_record_106_a_context_with_room_for_N_held_ways_holds_exactly_the_differences_of_size_at_most_N_so_it_resolves_the_circle_only_so_finely
import Definitions.Def_APF_B04_DeclaredInput
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.CapacityCountsWhatIsHeld

open APFPaper6.TurnRule3 APFSib.UnitWays APFOne.FamilyOnTheRing APFSib.TallyThm

/-- **1. Under P1, every family of what a context holds fits its capacity, at epsilon each.** -/
theorem where_a_contexts_capacity_counts_what_is_held_in_its_interface_every_family_of_what_it_holds_fits_its_capacity_at_epsilon_each
    {M Ctx : Type*} (inside : Ctx → Finset M) (cap : Ctx → ℕ) (eps : ℕ)
    (hcap : ∀ g, cap g = (inside g).card * eps) (g : Ctx) (S : Finset M) (hS : S ⊆ inside g) :
    S.card * eps ≤ cap g := by
  rw [hcap g]
  exact Nat.mul_le_mul_right eps (Finset.card_le_card hS)

/-- **2. Under P1, the held rings of a context, each one of what it holds and no two the same, are at most
capacity over epsilon.** Record 106's ceiling, by row 426. -/
theorem so_the_held_rings_of_a_context_each_one_of_what_it_holds_and_no_two_the_same_are_at_most_capacity_over_epsilon
    {M Ctx R : Type*} [Fintype R] (inside : Ctx → Finset M) (cap : Ctx → ℕ) (eps : ℕ) (heps : 0 < eps)
    (hcap : ∀ g, cap g = (inside g).card * eps) (g : Ctx)
    (on : R → M) (hon : Function.Injective on) (hin : ∀ r, on r ∈ inside g) :
    Fintype.card R ≤ cap g / eps := by
  refine APFSib.TheEpsilonLink.where_each_held_ring_is_a_distinction_of_its_context_no_two_the_same_and_the_contexts_distinctions_at_epsilon_each_fit_its_capacity_together_the_held_rings_are_at_most_capacity_over_epsilon
    (D := {m // m ∈ inside g}) (fun r => ⟨on r, hin r⟩) ?_ (cap g) eps heps ?_
  · intro a b hab
    exact hon (congrArg Subtype.val hab)
  · rw [Fintype.card_coe, hcap g]

/-- **3. Under P1, a family on the ring whose rings are each one of what its context holds, no two the
same, has twice each part of its number at most capacity over epsilon.** By row 422. -/
theorem a_family_on_the_ring_whose_rings_are_each_one_of_what_its_context_holds_has_twice_each_part_of_its_number_at_most_capacity_over_epsilon
    {M Ctx : Type*} (inside : Ctx → Finset M) (cap : Ctx → ℕ) (eps : ℕ) (heps : 0 < eps)
    (hcap : ∀ g, cap g = (inside g).card * eps) (g : Ctx) (fam : Family)
    (mark : Fin fam.length × Bool → M) (hmark : Function.Injective mark) (hin : ∀ r, mark r ∈ inside g) :
    2 * fam.length ≤ cap g / eps ∧
      2 * |(numT (tallyOf fam)).r| ≤ ((cap g / eps : ℕ) : ℤ) ∧
      2 * |(numT (tallyOf fam)).x| ≤ ((cap g / eps : ℕ) : ℤ) ∧
      2 * |(numT (tallyOf fam)).y| ≤ ((cap g / eps : ℕ) : ℤ) ∧
      2 * |(numT (tallyOf fam)).z| ≤ ((cap g / eps : ℕ) : ℤ) := by
  have h2 := so_the_held_rings_of_a_context_each_one_of_what_it_holds_and_no_two_the_same_are_at_most_capacity_over_epsilon
    inside cap eps heps hcap g mark hmark hin
  have hc : Fintype.card (Fin fam.length × Bool) = 2 * fam.length := by
    simp [Fintype.card_prod, Nat.mul_comm]
  rw [hc] at h2
  exact APFSib.OneMarkARing.where_each_held_way_uses_epsilon_of_the_capacity_a_family_in_one_context_has_at_most_capacity_over_epsilon_rings_and_twice_each_part_of_its_number_is_at_most_that
    (cap g) eps heps fam ((Nat.le_div_iff_mul_le heps).mp h2)

/-- **4. Under P1, an interface inside another has no more capacity.** -/
theorem where_capacity_counts_what_is_held_an_interface_inside_another_has_no_more_capacity
    {M Ctx : Type*} (inside : Ctx → Finset M) (cap : Ctx → ℕ) (eps : ℕ)
    (hcap : ∀ g, cap g = (inside g).card * eps) (g g' : Ctx) (h : inside g ⊆ inside g') :
    cap g ≤ cap g' := by
  rw [hcap g, hcap g']
  exact Nat.mul_le_mul_right eps (Finset.card_le_card h)

/-- **5. Under P1 and P2, every context's capacity is at most the universe's count at epsilon each, and
B04's typed form holds.** The typed form asks only that capacity is not below nought. -/
theorem in_a_finite_universe_every_contexts_capacity_is_at_most_the_universes_count_at_epsilon_each_and_B04s_typed_form_holds
    {M Ctx : Type*} [Fintype M] (inside : Ctx → Finset M) (cap : Ctx → ℕ) (eps : ℕ)
    (hcap : ∀ g, cap g = (inside g).card * eps) :
    (∀ g, cap g ≤ Fintype.card M * eps) ∧ APFB04.B04FiniteCapacity (fun g => ((cap g : ℕ) : ℝ)) := by
  refine ⟨fun g => ?_, fun g => Nat.cast_nonneg _⟩
  rw [hcap g]
  exact Nat.mul_le_mul_right eps (Finset.card_le_univ _)

/-- **6. Under P1 and P2, no context has room for more than the universe holds, so no family of contexts
has room without bound.** -/
theorem in_a_finite_universe_no_context_has_room_for_more_than_the_universe_holds_so_no_family_of_contexts_has_room_without_bound
    {M Ctx : Type*} [Fintype M] (inside : Ctx → Finset M) (cap : Ctx → ℕ) (eps : ℕ) (heps : 0 < eps)
    (hcap : ∀ g, cap g = (inside g).card * eps) :
    (∀ g, cap g / eps ≤ Fintype.card M) ∧ ¬ ∀ B : ℕ, ∃ g, B ≤ cap g / eps := by
  have h1 : ∀ g, cap g / eps ≤ Fintype.card M := by
    intro g
    rw [hcap g, Nat.mul_div_cancel _ heps]
    exact Finset.card_le_univ _
  refine ⟨h1, fun h => ?_⟩
  obtain ⟨g, hg⟩ := h (Fintype.card M + 1)
  have h3 := h1 g
  omega

/-- **7. So under P1 and P2, where a tally of ways fits its context's room, no context holds the direction
of one and the universe's count.** By the builder's row 360, statement 5. -/
theorem so_in_a_finite_universe_where_a_tally_of_ways_fits_its_contexts_room_no_context_holds_the_direction_of_one_and_the_universes_count
    {M Ctx : Type*} [Fintype M] (inside : Ctx → Finset M) (cap : Ctx → ℕ) (eps : ℕ) (heps : 0 < eps)
    (hcap : ∀ g, cap g = (inside g).card * eps) (g : Ctx) (h : Bool) (n : Tally) (hn : ∀ w, 0 ≤ n w)
    (hroom : countOn h n ≤ ((cap g / eps : ℕ) : ℤ)) (k : ℤ) (hk : k ≠ 0) :
    ¬ (n (h, false, false) - n (h, true, true) = k ∧
        n (h, false, true) - n (h, true, false) = k * ((Fintype.card M : ℕ) : ℤ)) := by
  have h1 := (in_a_finite_universe_no_context_has_room_for_more_than_the_universe_holds_so_no_family_of_contexts_has_room_without_bound
    inside cap eps heps hcap).1 g
  have h2 : countOn h n ≤ ((Fintype.card M : ℕ) : ℤ) := le_trans hroom (by exact_mod_cast h1)
  exact APFPaper5.K1.CircleToTheRoom.no_room_of_N_ways_holds_the_direction_of_one_and_N
    h (Fintype.card M) n hn h2 k hk

/-- **8. Control. With a finite universe and no sentence that capacity counts what is held, a context
holds more than capacity over epsilon.** -/
theorem control_in_a_finite_universe_where_capacity_is_not_said_to_count_what_is_held_a_context_holds_more_than_capacity_over_epsilon
    (cap eps : ℕ) :
    ∃ (N : ℕ) (inside : Finset (Fin N)), cap / eps < inside.card :=
  ⟨cap / eps + 1, Finset.univ, by simp⟩

/-- **9. Control. Under P1 with no finite universe, interfaces of every size give a family of contexts
whose room has no bound.** -/
theorem control_where_capacity_counts_what_is_held_and_the_universe_is_not_finite_interfaces_of_every_size_give_room_without_bound
    (eps : ℕ) (heps : 0 < eps) :
    ∃ (inside : ℕ → Finset ℕ) (cap : ℕ → ℕ),
      (∀ g, cap g = (inside g).card * eps) ∧ ∀ B : ℕ, ∃ g, B ≤ cap g / eps := by
  refine ⟨fun g => Finset.range g, fun g => g * eps, fun g => by simp, fun B => ⟨B, ?_⟩⟩
  show B ≤ B * eps / eps
  rw [Nat.mul_div_cancel _ heps]

end APFSib.CapacityCountsWhatIsHeld
