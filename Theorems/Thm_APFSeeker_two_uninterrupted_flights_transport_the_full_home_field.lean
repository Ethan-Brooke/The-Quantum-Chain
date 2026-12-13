/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 137
name: APFSeeker_two_uninterrupted_flights_transport_the_full_home_field
title: Two uninterrupted flights transport both product terms for twenty-four ticks on each way
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 137. Paper 24 Supplement v1.5, definition of the cross-branch matrix element; Seeker 134 native four-lap product transport and full input decomposition.
statement: The second native flight acts on the entire first output field. On every original home input its full output is the sum of the two product fields with the original home impulses each evolved for twenty-four ticks.
-/
import Theorems.Thm_APFSeeker_the_original_four_lap_field_transfer_has_the_signed_link_gain

set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open Seeker.Field134
namespace Seeker.Field137

theorem twoFlights (u : V3 → Num4) : flight 12 (flight 12 u) = flight 24 u := rfl

theorem transportedTwice (a b c d : ℤ) :
    out (out (input a b c d)) =
      plus (pairF (flight 24 (basis true)) (scale a b (flight 24 (basis false))))
        (pairF (flight 24 (basis false)) (scale c d (flight 24 (basis true)))) := by
  rw [transported]
  simp only [out,lapsAdd,firstProduct,secondProduct,four,flightScale,twoFlights]

end Seeker.Field137
