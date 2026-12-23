/-
name: APFVoid_TheSpatialColourOfAPairOfPlacesAndRunsOfStepsThatKeepBlanksBlank
title: The spatial colour of a pair of places, and runs of steps that keep blanks blank
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. color, onColor: a cell's colour, and a field on one colour. Step, Run: the steps, and runs of them.
 2. atRelay, probe: the field at the relay, and a test field.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheCellsBetweenTheTwoPortsTheirExchangesAndTheRelayBesideTheNearPort
import Theorems.Thm_APFVoid_three_neighbour_exchanges_the_relay_and_the_same_three_back_make_the_mounted_inlet_whatever_stands_between

set_option autoImplicit false

namespace Astra.SpatialClock093

open APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField zeroJ)

open MarkGrid (ahead behind)

open Seeker.Phase126 (height)

open TicksBeforePair (site)

open InletWiring093 (near middle far left right gather meet swap pull)

open InletRelay093 (Setting route)

open PortFlight093 (seed)

def color (p q : V3) : ℤ := (height p + height q) % 2

/-- Occupied cells of the raw joint all belong to one spatial color. -/
def onColor (d : ℤ) (F : JField) : Prop :=
  ∀ p q, color p q ≠ d % 2 → F p q = zeroJ

/-- Only empty-input behavior is constrained. A stay can mask or transform
    differently at every cell. On a hop the whole field uses the same clock. -/
inductive Step (F G : JField) : Prop where
  | stay (h : ∀ p q, F p q = zeroJ → G p q = zeroJ)
  | first (k : Fin 3) (h : ∀ p q, F (behind k p) q = zeroJ →
      F (ahead k p) q = zeroJ → G p q = zeroJ)
  | second (k : Fin 3) (h : ∀ p q, F p (behind k q) = zeroJ →
      F p (ahead k q) = zeroJ → G p q = zeroJ)

inductive Run (F : JField) : JField → Prop where
  | start : Run F F
  | next {G H : JField} : Run F G → Step G H → Run F H

/-- The signed active cut before the return on the actual one-packet input. -/
def atRelay (s : Setting) := meet s (pull gather seed)

/-- An even test field with both an occupied home and an arbitrary chosen
    second marker. We use the original home joint for both. -/
def probe (z : V3) : JField := fun p q =>
  if p=site ∧ (q=site ∨ q=z) then FixedReference093.home else zeroJ

end Astra.SpatialClock093
