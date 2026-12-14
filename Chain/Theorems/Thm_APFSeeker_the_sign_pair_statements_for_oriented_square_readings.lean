/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_the_sign_pair_statements_for_oriented_square_readings
title: Sign pair in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, SignPair143.lean and its original source and build records.
statement: Either positive side offer is evaluated on the same native-cut field; the chosen side is supplied to the actual make. Both signed preparations have a successful side, unique on this comparison.
-/
import Definitions.Def_APFSeeker_TheSignPairForOrientedSquareReadings

set_option autoImplicit false

namespace Seeker.SignPair143

open APFOne APFOne.Quarter APFPaper6.TwoWaysGrid APFPaper6.TwoWays

open APFPaper6.TurnRule3

open APFOne.TicksBeforePair (site)

open Seeker.Native142 (slice)

open Seeker.SignProbe143 (value flightField)

open Seeker.Trial142 (reached served)

open Seeker.TrialField140 (liftRoom)

open Seeker.PlanarTrial142 (pick inlet)

theorem plus : value (Square143.links false) 11 detector = (Pickup142.zeroN,⟨-16,0,0,-16⟩) := by
  decide +kernel

theorem minus : value (Square143.links true) 11 detector = (⟨0,16,-16,0⟩,Pickup142.zeroN) := by
  decide +kernel

/-- Either positive side offer is evaluated on the same native-cut field; the
chosen side is supplied to the actual make. Both signed preparations have a
successful side, unique on this comparison. -/
theorem guard (neg side : Bool) (k : Fin 2) :
    openFirstAt detector side
      (reached 11 (actQO pick (inlet (liftRoom (Square143.links neg) (served k))))).1.1.2 ↔ side = neg := by
  rw [flightField]
  have opened (v : V3 → Joint2) : openFirstAt detector side (slice v) ↔ firstOpen side (v detector) := by
    constructor
    · rintro ⟨q,h⟩
      by_cases e : q = site
      · simpa [slice,e] using h
      · have h0 : firstOpen side zeroJ := by simpa [slice,e] using h
        cases side <;> exact False.elim (h0 rfl)
    · intro h
      exact ⟨site,by simpa [slice] using h⟩
  rw [opened]
  cases neg <;> cases side <;> simp [plus,minus,firstOpen]

end Seeker.SignPair143
