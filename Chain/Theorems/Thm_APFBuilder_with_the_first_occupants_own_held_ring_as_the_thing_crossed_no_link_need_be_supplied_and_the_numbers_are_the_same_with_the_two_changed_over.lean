/-
name: APFBuilder_with_the_first_occupants_own_held_ring_as_the_thing_crossed_no_link_need_be_supplied_and_the_numbers_are_the_same_with_the_two_changed_over
title: With the first occupant's own held ring as the thing crossed, no link need be supplied, and the numbers are the same with the two changed over
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/596 to 598, 21 December 2026; research, carried under record 196. Definitions are
 placed apart from theorems. No statement is changed.
status: PROVED (standard axioms), conditional as stated.
statement: in words.
 Given only P6's action said of a held ring:
 1. the ring's own ways have the number the occupant holds there, so the premise on the link is a theorem;
 2. with the two changed over the numbers are the same and only ring names change over (record 244), on sums too;
 3. a turn of either is a turn of what they hold together.
note: P6 says its action of a link. That it is so of a held ring at one place is record 243's picture.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_TwoOccupantsAtOnePlaceTheOneCarriedAcrossTheOther

set_option autoImplicit false

namespace Builder.OwnRing598

open APFOccupant.AnyRings APFOccupant.Crossings

variable {n m : ℕ}

theorem num_eq (t : WayN n → ℤ) (k : Fin n) : numN t k =
    ⟨t (k, false, false) + t (k, false, true) - t (k, true, false) - t (k, true, true),
      t (k, false, false) - t (k, false, true) + t (k, true, false) - t (k, true, true)⟩ := by
  unfold numN
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  apply Zsqrtd.ext <;> simp [APFMark.Inside.signZ] <;> ring

/-- The ring's own ways have the number the occupant holds there. This was `hlink`. -/
theorem its_own_number (S : WayN n → ℤ) (k : Fin n) : numN (ringOf S k) 0 = numN S k := by
  rw [num_eq, num_eq]; rfl

theorem num_knocked (t : WayN n → ℤ) (k : Fin n) : numN (knockedN t) k = iG * numN t k := by
  rw [num_eq, num_eq]
  apply Zsqrtd.ext <;> simp [knockedN, iG] <;> ring

variable (cross : (WayN 1 → ℤ) → GaussianInt → GaussianInt)

variable (hact : ∀ R z, cross R z = numN R 0 * z)
include hact

theorem it_is_the_product (S : WayN n → ℤ) (T : WayN m → ℤ) (k : Fin n) (j : Fin m) :
    together cross S T k j = numN S k * numN T j := by
  rw [together, hact, its_own_number]

/-- **The sentence of record 244.** Change the two over: the numbers they hold together are the same, and only the names of
the rings change over. -/
theorem changed_over (S : WayN n → ℤ) (T : WayN m → ℤ) (k : Fin n) (j : Fin m) :
    together cross T S j k = together cross S T k j := by
  rw [it_is_the_product cross hact, it_is_the_product cross hact]; ring

/-- It holds of sums of pairs also, taken as one whole and with no turn. -/
theorem changed_over_on_sums {ι : Type*} (s : Finset ι) (S : ι → WayN n → ℤ) (T : ι → WayN m → ℤ)
    (k : Fin n) (j : Fin m) :
    ∑ p ∈ s, together cross (T p) (S p) j k = ∑ p ∈ s, together cross (S p) (T p) k j :=
  Finset.sum_congr rfl fun p _ => changed_over cross hact (S p) (T p) k j

/-- P10's second sentence. -/
theorem a_turn_of_either (S : WayN n → ℤ) (T : WayN m → ℤ) (k : Fin n) (j : Fin m) :
    together cross (knockedN S) T k j = iG * together cross S T k j ∧
      together cross S (knockedN T) k j = iG * together cross S T k j := by
  simp only [it_is_the_product cross hact, num_knocked]
  constructor <;> ring

end Builder.OwnRing598

open Builder.OwnRing598
