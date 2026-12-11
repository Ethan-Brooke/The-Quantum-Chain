/-
APF Foundation Ledger — theorem node DRAFT (Sib, side pass 12, 2026-12-09; carried into the master tree by the builder,
 2026-12-09 16:02; not gated, not reviewed). The code below this header is hers, unchanged but for its definitions,
 moved to Def_APFOccupant_OneOccupantOfTwoRingsItsGaussianNumberPerRingTheKnockOfEachRingTheCommonKnockAndTheQuarterTurnOfItsHeadings.
name: APFOccupant_on_one_occupant_of_two_rings_knocking_one_ring_and_turning_its_headings_do_not_commute_the_common_knock_commutes_with_both
title: On one occupant of two rings: knocking one ring and turning its headings do not commute; their squares
 anticommute; the common knock (every ring knocked) commutes with both
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's side pass 12, theorem file sha256 8197cfcaa1683dc55c29d38451f1a318b37815ad0d5711975425a6ae0c6ebf4a. Carried on
 the author to this seat, 2026-12-09 15:55 Pacific: "yes and yes" (record 144, and this seat's part of Auditor 023,
 the four-component joint test, for which Sib asks these files carried: MSG sib 286 section 3).
status: PROVED.
statement: in words (Sib's). 1. Knocking ring 0 and turning the headings do not commute. 2. Knocking ring 0 twice (Z)
 and the heading turn (X) anticommute: ZX = -XZ. 3. The common knock, every ring knocked (row 528, statement 9),
 commutes with both. 4. Knocking ring 0 and knocking ring 1 commute.
note: Both steps are those of record 144. The ends of record use only the common knock, which commutes with every
 step: so they are commutative (the CHECK page's Finding 3). In the original W-04, Seeker 082 runs both steps on the
 two mark memories (struck82, oriented82); that is in the Seeker's package, not here.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_OneOccupantOfTwoRingsItsGaussianNumberPerRingTheKnockOfEachRingTheCommonKnockAndTheQuarterTurnOfItsHeadings

set_option autoImplicit false

namespace APFOccupant.TwoRings

/-- **1. Knocking ring 0 and turning the headings do not commute.** -/
theorem knock_one_ring_and_turn_do_not_commute :
    knock0 (turnHeadings ⟨1, 0⟩) ≠ turnHeadings (knock0 ⟨1, 0⟩) := by
  intro h
  have h2 := congrArg (fun x => (Two.v x).im) h
  simp [knock0, turnHeadings, iG] at h2

/-- **2. Z = knock ring 0 twice, X = the heading turn: ZX = -XZ.** -/
theorem z_and_x_anticommute (x : Two) :
    knock0 (knock0 (turnHeadings x)) = negT (turnHeadings (knock0 (knock0 x))) := by
  ext <;> simp [knock0, turnHeadings, negT, iG]

/-- **3. The common knock commutes with knocking one ring and with turning the headings.** -/
theorem the_common_knock_commutes (x : Two) :
    knockAll (knock0 x) = knock0 (knockAll x) ∧ knockAll (turnHeadings x) = turnHeadings (knockAll x) := by
  refine ⟨?_, ?_⟩ <;> ext <;> simp [knockAll, knock0, turnHeadings]

/-- **4. Knocking ring 0 and knocking ring 1 commute.** -/
theorem knocks_of_two_rings_commute (x : Two) : knock0 (knock1 x) = knock1 (knock0 x) := by
  ext <;> simp [knock0, knock1]

end APFOccupant.TwoRings
