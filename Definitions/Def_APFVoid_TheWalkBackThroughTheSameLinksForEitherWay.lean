/-
name: APFVoid_TheWalkBackThroughTheSameLinksForEitherWay
title: The walk back through the same links, for either way
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. backSecond, backFirst: the walk back lifted to joint fields. Z: nought.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_undoing_a_tick_through_any_links_is_the_tick_through_the_same_links_in_one_frame_so_undoing_a_run_reverses_its_axes_and_turns_no_link_over
import Theorems.Thm_APFSib_the_grids_tick_read_through_quarter_turn_links_carries_a_quarter_turn_made_place_by_place_and_no_tick_through_links_carries_a_side_exchange
import Definitions.Def_APFVoid_TheSpatialColourOfAPairOfPlacesAndRunsOfStepsThatKeepBlanksBlank
import Theorems.Thm_APFVoid_a_neighbour_tick_flips_the_colour_of_every_occupied_cell_so_no_run_of_such_steps_makes_a_neighbour_exchange

set_option autoImplicit false

namespace Astra.SpatialSuppliers093

open APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField zeroJ swapJ)

open MarkGrid (ahead behind)

open TicksBeforePair (site)

open APFSib.Links APFSib.Undoing

open SpatialClock093 (Step)

open PortFlight093 (seed)

abbrev Z : Num4 := ⟨0,0,0,0⟩

/-- Lift Sib's exact walk back to the same rows as his forward tick. -/
def backSecond (k : Fin 3) (L : V3 → ZMod 4) (F : JField) : JField := fun p q =>
  (tickBack k L (fun x => (F p x).1) q,tickBack k L (fun x => (F p x).2) q)

def backFirst (k : Fin 3) (L : V3 → ZMod 4) (F : JField) : JField := fun p q =>
  swapJ (tickBack k L (fun x => (swapJ (F x q)).1) p,tickBack k L (fun x => (swapJ (F x q)).2) p)

end Astra.SpatialSuppliers093
