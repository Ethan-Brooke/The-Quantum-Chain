/-
name: APFVoid_FieldsOnThePlacesWhereTheSecondWaysYPlusZIsEven
title: Fields on the places where the second way's y + z is even
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. band, offset, clocked: the class, and its form at each clock.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheTwelveHopPathOfEachHeadingBetweenTheTwoPortsAndTheirSumAsAFieldMap
import Definitions.Def_APFVoid_TheSpatialColourOfAPairOfPlacesAndRunsOfStepsThatKeepBlanksBlank
import Theorems.Thm_APFVoid_two_grid_words_of_twelve_hops_one_for_each_heading_added_carry_the_whole_joint_from_one_port_to_the_other
import Theorems.Thm_APFVoid_a_neighbour_tick_flips_the_colour_of_every_occupied_cell_so_no_run_of_such_steps_makes_a_neighbour_exchange

set_option autoImplicit false

namespace Astra.WordExchange093

open APFPaper6 APFPaper6.TurnRule3 APFOne

open TicksBeforePair (site)

open TwoWaysGrid (JField zeroJ tickFirst tickSecond madeFirstF madeSecondF swapJ)

open GridK4 (GenF Words1 Words2 walk1 walk2 fadd fneg)

open MarkGrid (ahead behind)

open InletWiring093 (near middle far right swap)

open SpatialClock093 (probe)

open WordTransport093 (InRing)

def band (F : JField) := ∀ p q, (q.y+q.z)%2 ≠ 0 → F p q = zeroJ

def offset (k : Fin 3) : ℤ := if k=2 then 1 else 0

def clocked (k : Fin 3) (d : ℤ) (F : JField) :=
  ∀ p q, (q.y+q.z+offset k)%2 ≠ d → F p q = zeroJ

end Astra.WordExchange093
