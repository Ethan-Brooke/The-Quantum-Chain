/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOccupant_TheStripsSuperpositionFormReEntryOfTheTwoSidesTheCrossingOfOneTheRoundTheRoundTheOtherWayAndBothWaysHeldTogether
title: The strip's superposition form: re-entry of the two sides, the crossing of one, the round, the round the
 other way, and both ways held together
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-12 08:25 Pacific: "this is it - lets go... you can put
 seeker on the hunt here too if that helps", to this seat's question of 08:21: start with tests 1 and 2 of the
 review of that hour (type S1 to S3; derive records 144 and 165 and hσ from them). The review is
 REVIEW_by_the_builder_today_put_together_passes_599_to_604_and_the_Mobius_strips_superposition_form_weighed_as_the
 _sole_input. Also drawn on: the author's view of 7 December (the tube form comes from the Möbius strip in the raw
 form), record 145 (a hold is the occupant's moments of re-entry superposed), pass 602.
status: SUPPLIED. Typing choices of this seat, each a reading of the review's S, named below. Nothing here is an
 input.
statement: definitions, over the two sides of a form valued in any ring.
 1. reenter: re-entry, S1. The form's two sides go round into each other: (a, b) to (b, a).
 2. crossOne: the crossing of one side, S2: (a, b) to (-a, b).
 3. round: one round of re-entry crosses one side, S2: crossOne after reenter.
 4. roundBack: the round the other way, made as the round walked back: its two steps undone in reverse order.
 5. bothWays: S3, held both ways round at once, read as the two rounds side by side.
note: Reading S3 as a side-by-side sum is this seat's choice; record 145 speaks of moments superposed.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Algebra.Group.Prod

set_option autoImplicit false

namespace APFOccupant.StripForm

/-- S1. Re-entry: the form's two sides go round into each other. -/
def reenter {R : Type*} (x : R × R) : R × R := (x.2, x.1)
/-- S2. The crossing of one side. -/
def crossOne {R : Type*} [Neg R] (x : R × R) : R × R := (-x.1, x.2)
/-- S2. One round of re-entry crosses one side. -/
def round {R : Type*} [Neg R] (x : R × R) : R × R := crossOne (reenter x)
/-- The round the other way: the round walked back, its steps undone in reverse order. -/
def roundBack {R : Type*} [Neg R] (x : R × R) : R × R := reenter (crossOne x)
/-- S3. Held both ways round at once: the two rounds side by side. -/
def bothWays {R : Type*} [AddCommGroup R] (x : R × R) : R × R := round x + roundBack x

end APFOccupant.StripForm
