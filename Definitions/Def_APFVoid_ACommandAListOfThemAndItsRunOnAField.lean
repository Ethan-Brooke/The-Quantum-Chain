/-
name: APFVoid_ACommandAListOfThemAndItsRunOnAField
title: A command, a list of them, and its run on a field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. Command, act, execute: a command, what it does, and a list run in order.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFVoid_the_original_native_words_and_any_command_that_acts_cell_by_cell_are_among_those_commands

set_option autoImplicit false

namespace Astra.SpatialCalibration093

open APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField zeroJ)

open TicksBeforePair (site)

open APFSib.Links

open SpatialEndpoint093 (Reference forward backward)

open InletWiring093 (right)

open PortFlight093 (seed)

/-- An actual command, including every chosen link or phase. The same list
    can be replayed on the isolated reference and on the one-packet source. -/
inductive Command where
  | phase (g : V3 → V3 → ZMod 4)
  | hop (way : Bool) (axis : Fin 3) (links : V3 → ZMod 4)
  | back (way : Bool) (axis : Fin 3) (links : V3 → ZMod 4)
  | make (p : V3) (s : Bool)
  | wayMake (w : Bool) (p : V3) (s : Bool)

def act : Command → JField → JField
  | .phase g => turnJointAt g
  | .hop b k l => forward b k l
  | .back b k l => backward b k l
  | .make p s => TwoWaysGrid.madePairF p s
  | .wayMake w p s => TwoWaysGrid.madeF w p s

def execute (w : List Command) (F : JField) : JField := w.foldl (fun G a => act a G) F

end Astra.SpatialCalibration093
