/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOccupant_TheStripsRoundTakenOnEveryRingInCommonAndAPairOfRealsReadAsOneComplexNumber
title: The strip's round taken on every ring in common, and a pair of reals read as one complex number
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's paste to this seat, 2026-12-12 11:42 Pacific, of Sib's team tracker, which lists B4 (R 179's
 clause 2: the strip's round keeps K1's table) as waiting on the builder, with the Seeker's 141 candidate sent for
 the builder's assembly. Assembled from the Seeker's 141 (Closet 5621b29, seeker/141/src/table/RoundTable141.lean,
 definitions value and together), renamed and moved out of the theorem file. Drawn on: pass 605 (row 890).
status: SUPPLIED. Typing choices, named below. Nothing here is an input.
statement: definitions only, and no claim.
 1. asNumber s: a ring's two sides, a pair of reals, read as one complex number on each ring (first as the real
    part, second as the imaginary part).
 2. roundInCommon s: pass 605's round taken on every ring at once.
note: R 182 reads pass 605's re-entry and crossing as the calculus's own; the round is their composite.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TheStripsSuperpositionFormReEntryOfTheTwoSidesTheCrossingOfOneTheRoundTheRoundTheOtherWayAndBothWaysHeldTogether
import Mathlib.Data.Complex.Basic

set_option autoImplicit false

namespace APFOccupant.RoundAndKOnesTable

variable {n : ℕ}

/-- A ring's two sides, a pair of reals, read as one complex number on each ring. -/
def asNumber (s : Fin n → ℝ × ℝ) : Fin n → ℂ := fun j => ⟨(s j).1, (s j).2⟩

/-- Pass 605's round taken on every ring at once. -/
def roundInCommon (s : Fin n → ℝ × ℝ) : Fin n → ℝ × ℝ := fun j => APFOccupant.StripForm.round (s j)

end APFOccupant.RoundAndKOnesTable
