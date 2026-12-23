/-
name: APFVoid_TheCellsBetweenTheTwoPortsTheirExchangesAndTheRelayBesideTheNearPort
title: The cells between the two ports, their exchanges, and the relay beside the near port
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. strip, left, right, near, middle, far: the cells. pull, swap, gather: a field moved, one exchange, all three.
 2. meet, circuit: the relay beside the near port, and the whole.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.Def_APFVoid_TheTwoPortRelayMountedAtTheInletOfWriter093ItsSettingsAndTheFieldEachGives
import Theorems.Thm_APFVoid_a_two_port_relay_mounted_at_the_inlet_gives_plus_four_nought_or_minus_four_and_leaves_every_other_cell_as_it_was

set_option autoImplicit false

namespace Astra.InletWiring093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField zeroJ)

open APFOne.TicksBeforePair (site)

open Seeker.Ports093 (port93)

open Astra.InletRelay093 (Setting lane output route)

/-- Nearest-neighbour coordinates along the original z direction. -/
def strip (z : ℤ) : V3 := ⟨0,-2,z⟩

abbrev left := port93 false

abbrev right := port93 true

def near := strip (-1)

def middle := strip 0

def far := strip 1

def pull (e : V3 ≃ V3) (F : JField) : JField := fun p q => if p=site then F p (e q) else F p q

def swap (a b : V3) := pull (Equiv.swap a b)

def gather : V3 ≃ V3 := ((Equiv.swap near middle).trans (Equiv.swap middle far)).trans (Equiv.swap far right)

def meet (s : Setting) (F : JField) : JField := fun p q =>
  let out := output s (F site left) (F site near)
  if p=site ∧ q=left then out.1 else if p=site ∧ q=near then out.2 else F p q

def circuit (s : Setting) (F : JField) := pull gather.symm (meet s (pull gather F))

end Astra.InletWiring093
