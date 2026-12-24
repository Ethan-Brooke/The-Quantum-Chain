/-
name: APFVoid_TheOutermostPlacesTheTwoWaysReachOnTheGridAndALapOfEach
title: The outermost places the two ways reach on the grid, and a lap of each
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, two held routes, Closet void/held-route-counts-096, 23 December 2026, message 033; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is dropped for that,
 and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 level, diagonal: the sum of a place's coordinates, and a place on the diagonal. contrast: a number that is not nought where the joint is not. Rim: blank past the two edges, and not blank there. firstLap, secondLap: one
 lap of each way.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_FourPacketsAtFourPlacesOnTheGridTheWordThatMergesThemAndTheQuestionAfterIt
import Theorems.Thm_APFVoid_four_packets_at_four_places_are_merged_by_one_fixed_paid_word_into_a_room_that_keeps_their_sum_alone_and_no_one_word_can_prepare_two_different_choices

set_option autoImplicit false

namespace Astra.RouteRim096

open APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField zeroJ tickFirst tickSecond swapJ)

open MarkGrid (ahead behind tickField)

open TicksBeforePair (site)

def level (p : V3) : ℤ := p.x+p.y+p.z

def diagonal (x : ℤ) : V3 := ⟨x,x,x⟩

/-- Contract the two local headings against (1,i) and (1,-i). This witnesses
nonvanishing of a reached cell and need never be supplied as a detector. -/
def contrast (j : TwoWays.Joint2) : ℤ × ℤ :=
  (j.1.r + j.1.z - j.2.x + j.2.y, j.1.x - j.1.y + j.2.r + j.2.z)

structure Rim (F : JField) (p q : V3) : Prop where
  first : ∀ i j, level p < level i → F i j = zeroJ
  second : ∀ i j, level j < level q → F i j = zeroJ
  live : contrast (F p q) ≠ (0,0)

def firstLap : JField → JField := tickFirst 0 ∘ tickFirst 2 ∘ tickFirst 1

def secondLap : JField → JField := tickSecond 0 ∘ tickSecond 2 ∘ tickSecond 1

end Astra.RouteRim096
