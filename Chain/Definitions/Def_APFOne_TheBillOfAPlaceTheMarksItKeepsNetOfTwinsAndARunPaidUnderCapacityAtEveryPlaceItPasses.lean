/-
APF Foundation Ledger — definition node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 722; research, record 196)
name: APFOne_TheBillOfAPlaceTheMarksItKeepsNetOfTwinsAndARunPaidUnderCapacityAtEveryPlaceItPasses
title: The bill of a place, the marks it keeps net of twins; and a run paid under capacity at every place it
 passes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 10:33 Pacific: "proceed", to step 4 of the plan for deriving the
 grid: the edge from capacity. B06 (every process pays epsilon for each record it keeps, epsilon positive and fixed
 by the context), B04 (capacity at each context, not below nought), record 124 (a kept record is a mark that stays
 drawn), the basement's oriented multiplicity (a mark beside its reverse leaves nothing), record 208 (a making's
 record is its axis and side, the mark it draws).
status: SUPPLIED definitions; nothing here is an input or a claim.
statement: in words.
 1. keptMarks ax m: the marks a place keeps, net of twins: for each axis, how many of its mark, or of its twin,
    stay drawn once each mark beside its twin has left nothing.
 2. l1 v: the sum over axes of a count's size, how many steps it is from nought.
 3. Paid tw ax ε C w: a run of hops (each drawing an axis mark or its twin) from a place that keeps nothing is paid
    under capacity C at every place it passes: at each place along it, epsilon times the marks kept there is at
    most C.
note: The reading of B06 used here, that what is billed is the marks kept net of twins, is this seat's; it is the
 kept-record sentence with oriented multiplicity (a mark beside its twin leaves nothing, so neither is kept). Two
 other readings are named in the theorem file's note. Research row: not an installed count change (record 196). No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No
 claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_PlacesReadAsTheOrientedCountOfKeptMarksAHopDrawingAnAxisMarkAndTheOccupantsQuarterTurnsAsAxisMarksWithTheirReversesAsTwins
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

namespace APFOne.CapacityEdge

open APFOriented APFOne.PlacesFromMarks

/-- 1. The marks a place keeps, net of twins. -/
def keptMarks {X : Type*} {d : ℕ} (ax : Fin d → X) (m : Drawing X) : ℕ := ∑ i, (m (ax i)).natAbs

/-- 2. How many steps a count is from nought. -/
def l1 {d : ℕ} (v : Fin d → ℤ) : ℕ := ∑ i, (v i).natAbs

/-- 3. A run paid under capacity at every place it passes. -/
def Paid {X : Type*} [DecidableEq X] {d : ℕ} (tw : X → X) (ax : Fin d → X) (ε C : ℝ)
    (w : List (Fin d × Bool)) : Prop :=
  ∀ k : ℕ, ε * (keptMarks ax ((w.drop k).foldr (markHop tw ax) 0) : ℝ) ≤ C

end APFOne.CapacityEdge
