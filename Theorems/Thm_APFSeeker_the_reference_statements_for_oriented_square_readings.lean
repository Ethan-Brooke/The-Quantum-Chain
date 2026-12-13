/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_the_reference_statements_for_oriented_square_readings
title: Reference in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, Reference143.lean and its original source and build records.
statement: The supplied side offer at one physical detector selects the relative orientation.
-/
import Definitions.Def_APFSeeker_TheReferenceForOrientedSquareReadings

set_option autoImplicit false

namespace Seeker.Reference143

open APFOne APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFPaper6.TwoWays

open APFOne.TicksBeforePair (site)

open Seeker.Native142 (slice)

open Seeker.Trial142 (reached served)

open Seeker.TrialField140 (liftRoom)

open Seeker.PlanarTrial142 (pick inlet Flux)

open Seeker.SignPair143 (detector)

open Seeker.SignProbe143 (value flightFieldFor)

theorem sample (t r : Bool) : value (Patterns139.links (pattern t r)) 11 detector = joint t r := by
  cases t <;> cases r <;> decide +kernel

theorem localJoint (A : Flux) (t r : Bool) (box : Matches A t r) :
    value (Patterns139.links A) 11 detector = joint t r :=
  (Locality143.local A _ box).trans (sample t r)

/-- The complete joint at the detector after the source-side pickup. At every
second-way site away from the original receiver the joint is zero. -/
theorem actualJoint (A : Flux) (t r : Bool) (k : Fin 2) (box : Matches A t r) (q : V3) :
    (reached 11 (actQO pick (inlet (liftRoom (Patterns139.links A) (served k))))).1.1.2 detector q =
      if q = site then joint t r else zeroJ := by
  have off : A 0 1 = 0 := box 0 1 (by decide) (by decide) (by decide) (by decide)
  rw [flightFieldFor A off k 11]
  simp only [slice,localJoint A t r box]

/-- The supplied side offer at one physical detector selects the relative orientation. -/
theorem guard (A : Flux) (t r side : Bool) (k : Fin 2) (box : Matches A t r) :
    openFirstAt detector side
      (reached 11 (actQO pick (inlet (liftRoom (Patterns139.links A) (served k))))).1.1.2 ↔ side = (t ^^ r) := by
  have atSite : firstOpen side (joint t r) ↔ side = (t ^^ r) := by
    cases t <;> cases r <;> cases side <;> simp [firstOpen,joint]
  constructor
  · rintro ⟨q,h⟩
    rw [actualJoint A t r k box q] at h
    by_cases e : q = site
    · rw [if_pos e] at h
      exact atSite.mp h
    · rw [if_neg e] at h
      cases side <;> exact False.elim (h rfl)
  · intro h
    exact ⟨site,by rw [actualJoint A t r k box site,if_pos rfl]; exact atSite.mpr h⟩

end Seeker.Reference143
