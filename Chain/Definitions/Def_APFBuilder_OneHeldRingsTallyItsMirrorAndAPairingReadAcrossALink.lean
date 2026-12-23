/-
name: APFBuilder_OneHeldRingsTallyItsMirrorAndAPairingReadAcrossALink
title: One held ring's tally, its mirror, and a pairing read across a link
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/571 to builder/595 (MSG builder 571 to 595), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. Tally, num, unit, mirror: one ring's tally, its number, a tally of one held way, and the tally read the other way round.
 2. ReadAcross: what two hold is what the one holds, carried across a link that carries what the other holds.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_with_each_link_acting_as_its_number_the_circles_end_needs_no_walking_back_and_on_a_reversing_link_the_mirrored_back_hop_is_not_the_walk_back_of_the_hop_forward

set_option autoImplicit false

namespace Builder.OneUnitAcross595

open APFOccupant.AnyRings APFOccupant.Crossings

/-- One held ring's tally, and its number. -/
abbrev Tally : Type := WayN 1 → ℤ

def num (t : Tally) : GaussianInt := numN t 0

/-- A tally of one held way: one raw unit. -/
def unit (a b : Bool) : Tally := fun v => if v = (0, a, b) then 1 else 0

/-- The same tally read the other way round: its second output turned over. -/
def mirror (t : Tally) : Tally := fun v => t (v.1, v.2.1, !v.2.2)

variable {L : Type*} (cross : L → GaussianInt →+ GaussianInt) (carried : L → Tally)
  (hact : ∀ l z, cross l z = num (carried l) * z) (σ : GaussianInt →+* GaussianInt)

/-- The identification that is missing, for a joint reading `B` at one corner: what two hold is what the one holds, carried
across a link that carries what the other holds, up to one fixed number. -/
def ReadAcross (B : GaussianInt →+ GaussianInt →+ GaussianInt) : Prop :=
  ∃ c, ∀ (S T : Tally) (l : L), carried l = S → B (num S) (num T) = c * cross l (num T)

end Builder.OneUnitAcross595
