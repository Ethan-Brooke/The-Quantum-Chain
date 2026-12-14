/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-13, pass 653; research, record 196)
name: APFOccupant_on_n_held_rings_every_step_on_the_outputs_lifts_to_one_step_on_whole_held_states_and_if_it_respects_the_common_knock_on_the_outputs_its_lift_does_on_the_whole_states
title: On n held rings, every step on the outputs lifts to one step on whole held states; if it respects the common
 knock on the outputs, its lift does on the whole states
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-13 08:41 Pacific: "Proceed", on this seat's next step (MSG builder 375):
 the n-ring whole-state wrapper that Auditor 161 found absent ("a separate n-ring whole-state wrapper would extend
 the typed correspondence; it is not present in these exact files"). Built on K1's ring (side and eight marks; held;
 knock), the master's "a held ring knocked is held, its outputs a quarter turned", and row 937 (pass 647): a held
 state is fixed by its two outputs. Sib 441 (packet 13, respects_iff) classifies the steps on n rings' outputs that
 respect the common knock: the ring permutations with each ring knocked none, once, twice or three times.
status: PROVED (standard axioms).
statement: A context of n rings is a K1 state for each ring; its outputs are each ring's marks 3 and 7. H picks a held
 state for each pair of outputs. For any step g on the n rings' outputs, T is its lift: ring j goes to the held state
 whose outputs are g's ring j. (1) T lands on held rings. (2) On held rings, T is the only step to held rings with
 g's outputs. (3) If g respects the common knock on the outputs (the quarter turn (a, b) to (not b, a) on every
 ring), then on held rings T respects the common knock on the whole states. (4) The lift of a composite is the
 composite of the lifts, on held rings. (5) The lift of doing nothing is doing nothing, on held rings. (6) So if g
 has a left inverse g', the lift of g' undoes the lift of g on held rings, and the lift of g is one to one there.
 (7) The common knock on the outputs lifts to the common knock on the whole states.
note: With Sib 441, every step that record 193 admits on n rings' outputs (a ring permutation with each ring
 knocked none to three times) lifts to exactly one step on whole held states, which respects the common knock
 there and is undone by the lift of its inverse. This extends row 937's whole-held-state binding from two rings to n,
 on held rings only; off held rings T need not be one to one. It does not show any such step is the occupant's own
 re-entry, derives nothing from E4, and is no original B06 service, task or bill; record 193's adoption is the
 authority for the availability. Research row: not an installed count change (record 196). No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5,
 or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_on_whole_held_states_of_two_rings_the_heading_turn_is_one_step_fixed_by_its_outputs_a_hold_as_K2_types_it_that_respects_the_common_knock_and_carries_each_rings_side_across

set_option autoImplicit false

namespace APFOccupant.WholeHeldLift

open APFPaper5.K1.SideAndRing (St held knock)

/-- **1.** The lift lands on held rings. -/
theorem the_lift_lands_on_held_rings {n : ℕ} (H : Bool → Bool → St)
    (hH : ∀ a b : Bool, held (H a b) ∧ (H a b).2 3 = a ∧ (H a b).2 7 = b)
    (g : (Fin n → Bool × Bool) → (Fin n → Bool × Bool)) (T : (Fin n → St) → (Fin n → St))
    (hT : ∀ x j, T x j = H (g (fun i => ((x i).2 3, (x i).2 7)) j).1 (g (fun i => ((x i).2 3, (x i).2 7)) j).2)
    (x : Fin n → St) (j : Fin n) : held (T x j) := by
  rw [hT]
  exact (hH _ _).1

/-- **2.** On held rings, T is the only step to held rings with g's outputs. -/
theorem the_lift_is_fixed_by_the_step_on_outputs {n : ℕ} (H : Bool → Bool → St)
    (hH : ∀ a b : Bool, held (H a b) ∧ (H a b).2 3 = a ∧ (H a b).2 7 = b)
    (g : (Fin n → Bool × Bool) → (Fin n → Bool × Bool)) (T : (Fin n → St) → (Fin n → St))
    (hT : ∀ x j, T x j = H (g (fun i => ((x i).2 3, (x i).2 7)) j).1 (g (fun i => ((x i).2 3, (x i).2 7)) j).2)
    (x y : Fin n → St) (hy : ∀ j, held (y j))
    (hout : (fun j => ((y j).2 3, (y j).2 7)) = g (fun i => ((x i).2 3, (x i).2 7))) : y = T x := by
  funext j
  have e := congrFun hout j
  rw [hT]
  obtain ⟨h1, h3, h7⟩ := hH (g (fun i => ((x i).2 3, (x i).2 7)) j).1 (g (fun i => ((x i).2 3, (x i).2 7)) j).2
  exact APFOccupant.WholeHeldTurn.a_held_state_is_fixed_by_its_two_outputs _ _ (hy j) h1
    (by rw [h3, ← e]) (by rw [h7, ← e])

/-- **3.** If g respects the common knock on the outputs, its lift respects the common knock on whole held
states. -/
theorem the_lift_respects_the_common_knock {n : ℕ} (H : Bool → Bool → St)
    (hH : ∀ a b : Bool, held (H a b) ∧ (H a b).2 3 = a ∧ (H a b).2 7 = b)
    (g : (Fin n → Bool × Bool) → (Fin n → Bool × Bool)) (T : (Fin n → St) → (Fin n → St))
    (hT : ∀ x j, T x j = H (g (fun i => ((x i).2 3, (x i).2 7)) j).1 (g (fun i => ((x i).2 3, (x i).2 7)) j).2)
    (hg : ∀ o : Fin n → Bool × Bool, g (fun i => (!(o i).2, (o i).1)) = fun i => (!(g o i).2, (g o i).1))
    (x : Fin n → St) (hx : ∀ j, held (x j)) :
    (fun j => knock (T x j)) = T (fun j => knock (x j)) := by
  have q := APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter
  have hk : (fun i => ((knock (x i)).2 3, (knock (x i)).2 7)) =
      fun i => (!((fun i => ((x i).2 3, (x i).2 7)) i).2, ((fun i => ((x i).2 3, (x i).2 7)) i).1) := by
    funext i
    obtain ⟨-, h3, h7⟩ := q (x i) (hx i)
    rw [h3, h7]
  refine (the_lift_is_fixed_by_the_step_on_outputs H hH g T hT (fun j => knock (x j)) (fun j => knock (T x j))
    (fun j => (q _ (the_lift_lands_on_held_rings H hH g T hT x j)).1) ?_)
  funext j
  rw [hk, hg]
  obtain ⟨-, k3, k7⟩ := q _ (the_lift_lands_on_held_rings H hH g T hT x j)
  rw [k3, k7, hT]
  obtain ⟨-, h3, h7⟩ := hH (g (fun i => ((x i).2 3, (x i).2 7)) j).1 (g (fun i => ((x i).2 3, (x i).2 7)) j).2
  rw [h3, h7]

/-- **4.** On held rings, the lift of a composite is the composite of the lifts. -/
theorem the_lift_of_a_composite_is_the_composite_of_the_lifts {n : ℕ} (H : Bool → Bool → St)
    (hH : ∀ a b : Bool, held (H a b) ∧ (H a b).2 3 = a ∧ (H a b).2 7 = b)
    (g g' : (Fin n → Bool × Bool) → (Fin n → Bool × Bool)) (T T' T'' : (Fin n → St) → (Fin n → St))
    (hT : ∀ x j, T x j = H (g (fun i => ((x i).2 3, (x i).2 7)) j).1 (g (fun i => ((x i).2 3, (x i).2 7)) j).2)
    (hT' : ∀ x j, T' x j = H (g' (fun i => ((x i).2 3, (x i).2 7)) j).1 (g' (fun i => ((x i).2 3, (x i).2 7)) j).2)
    (hT'' : ∀ x j, T'' x j = H ((g' ∘ g) (fun i => ((x i).2 3, (x i).2 7)) j).1
      ((g' ∘ g) (fun i => ((x i).2 3, (x i).2 7)) j).2)
    (x : Fin n → St) : T' (T x) = T'' x := by
  have hout : (fun i => ((T x i).2 3, (T x i).2 7)) = g (fun i => ((x i).2 3, (x i).2 7)) := by
    funext i
    rw [hT]
    obtain ⟨-, h3, h7⟩ := hH (g (fun i => ((x i).2 3, (x i).2 7)) i).1 (g (fun i => ((x i).2 3, (x i).2 7)) i).2
    rw [h3, h7]
  funext j
  rw [hT', hT'', hout]
  rfl

/-- **5.** On held rings, the lift of doing nothing is doing nothing. -/
theorem the_lift_of_doing_nothing_is_doing_nothing {n : ℕ} (H : Bool → Bool → St)
    (hH : ∀ a b : Bool, held (H a b) ∧ (H a b).2 3 = a ∧ (H a b).2 7 = b) (T : (Fin n → St) → (Fin n → St))
    (hT : ∀ x j, T x j = H ((fun i => ((x i).2 3, (x i).2 7)) j).1 ((fun i => ((x i).2 3, (x i).2 7)) j).2)
    (x : Fin n → St) (hx : ∀ j, held (x j)) : T x = x := by
  funext j
  rw [hT]
  obtain ⟨h1, h3, h7⟩ := hH ((x j).2 3) ((x j).2 7)
  exact (APFOccupant.WholeHeldTurn.a_held_state_is_fixed_by_its_two_outputs _ _ (hx j) h1 h3.symm h7.symm).symm

/-- **6.** If g has a left inverse g', the lift of g' undoes the lift of g on held rings, so the lift of g is one
to one there. -/
theorem the_lift_of_a_left_inverse_undoes_the_lift_and_the_lift_is_one_to_one_on_held_rings {n : ℕ}
    (H : Bool → Bool → St) (hH : ∀ a b : Bool, held (H a b) ∧ (H a b).2 3 = a ∧ (H a b).2 7 = b)
    (g g' : (Fin n → Bool × Bool) → (Fin n → Bool × Bool)) (hinv : ∀ o, g' (g o) = o)
    (T T' : (Fin n → St) → (Fin n → St))
    (hT : ∀ x j, T x j = H (g (fun i => ((x i).2 3, (x i).2 7)) j).1 (g (fun i => ((x i).2 3, (x i).2 7)) j).2)
    (hT' : ∀ x j, T' x j = H (g' (fun i => ((x i).2 3, (x i).2 7)) j).1 (g' (fun i => ((x i).2 3, (x i).2 7)) j).2) :
    (∀ x : Fin n → St, (∀ j, held (x j)) → T' (T x) = x) ∧
      ∀ x y : Fin n → St, (∀ j, held (x j)) → (∀ j, held (y j)) → T x = T y → x = y := by
  have back : ∀ x : Fin n → St, (∀ j, held (x j)) → T' (T x) = x := by
    intro x hx
    rw [the_lift_of_a_composite_is_the_composite_of_the_lifts H hH g g' T T'
      (fun x j => H ((g' ∘ g) (fun i => ((x i).2 3, (x i).2 7)) j).1 ((g' ∘ g) (fun i => ((x i).2 3, (x i).2 7)) j).2)
      hT hT' (fun _ _ => rfl) x]
    exact the_lift_of_doing_nothing_is_doing_nothing H hH
      (fun y j => H ((g' ∘ g) (fun i => ((y i).2 3, (y i).2 7)) j).1 ((g' ∘ g) (fun i => ((y i).2 3, (y i).2 7)) j).2)
      (fun y j => by simp only [Function.comp_apply, hinv]) x hx
  refine ⟨back, fun x y hx hy e => ?_⟩
  rw [← back x hx, ← back y hy, e]

/-- **7.** The common knock on the outputs lifts to the common knock on the whole states, on held rings. -/
theorem the_common_knock_lifts_to_the_common_knock {n : ℕ} (H : Bool → Bool → St)
    (hH : ∀ a b : Bool, held (H a b) ∧ (H a b).2 3 = a ∧ (H a b).2 7 = b) (T : (Fin n → St) → (Fin n → St))
    (hT : ∀ x j, T x j = H (!((x j).2 7)) ((x j).2 3)) (x : Fin n → St) (hx : ∀ j, held (x j)) :
    T x = fun j => knock (x j) := by
  have q := APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter
  funext j
  rw [hT]
  obtain ⟨h1, h3, h7⟩ := hH (!((x j).2 7)) ((x j).2 3)
  obtain ⟨k1, k3, k7⟩ := q (x j) (hx j)
  exact APFOccupant.WholeHeldTurn.a_held_state_is_fixed_by_its_two_outputs _ _ h1 k1
    (by rw [h3, k3]) (by rw [h7, k7])

end APFOccupant.WholeHeldLift
