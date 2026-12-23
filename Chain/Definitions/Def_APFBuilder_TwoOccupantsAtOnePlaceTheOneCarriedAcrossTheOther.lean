/-
name: APFBuilder_TwoOccupantsAtOnePlaceTheOneCarriedAcrossTheOther
title: Two occupants at one place, the one carried across the other
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/596 to 598, 21 December 2026; research, carried under record 196. Definitions are
 placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. CarriedAcross596.together: what the second holds, carried across a link for each ring of the first. mirrorN: a tally
    read the other way round. part, jpart: the four numbers of the joint on file, as whole Gaussian numbers.
 2. OwnRing598.ringOf: one held ring of an occupant. together: what the second holds, carried across that ring itself.
note: record 243's picture (the author, 21 December 2026, 18:07), in two forms. It is not derived.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_with_each_link_acting_as_its_number_the_circles_end_needs_no_walking_back_and_on_a_reversing_link_the_mirrored_back_hop_is_not_the_walk_back_of_the_hop_forward
import Definitions.Def_APFPaper6_TwoWaysAtAPlace

set_option autoImplicit false

namespace Builder.CarriedAcross596

open APFOccupant.AnyRings APFOccupant.Crossings APFPaper6.TwoWays APFPaper6.TurnRule3

variable {n m : ℕ}

/-- A tally read the other way round: every way's second output turned over. -/
def mirrorN (t : WayN n → ℤ) : WayN n → ℤ := fun v => t (v.1, v.2.1, !v.2.2)

section

variable {L : Type*} (cross : L → GaussianInt →+ GaussianInt) (link : (WayN n → ℤ) → Fin n → L)

/-- **The picture.** What two occupants hold together: what the second holds, carried across the first. One number for
each ring of the first and each ring of the second. `link S k` carries what ring `k` of the first holds. -/
def together (S : WayN n → ℤ) (T : WayN m → ℤ) : Fin n → Fin m → GaussianInt :=
  fun k j => cross (link S k) (numN T j)

end

/-- A way's number on each of its two headings, as two whole Gaussian numbers. -/
def part (a : Num4) : Fin 2 → GaussianInt := ![⟨a.r, a.x⟩, ⟨a.y, a.z⟩]

/-- A joint's four numbers: the first way's heading, then the second's. -/
def jpart (J : Joint2) : Fin 2 → Fin 2 → GaussianInt := ![part J.1, part J.2]

end Builder.CarriedAcross596

namespace Builder.OwnRing598

open APFOccupant.AnyRings APFOccupant.Crossings

variable {n m : ℕ}

/-- One held ring of an occupant: its own ways on ring `k`. -/
def ringOf (S : WayN n → ℤ) (k : Fin n) : WayN 1 → ℤ := fun v => S (k, v.2)

variable (cross : (WayN 1 → ℤ) → GaussianInt → GaussianInt)

/-- What the second holds, carried across the first's own held rings. -/
def together (S : WayN n → ℤ) (T : WayN m → ℤ) : Fin n → Fin m → GaussianInt :=
  fun k j => cross (ringOf S k) (numN T j)

end Builder.OwnRing598
