/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 134
name: APFSeeker_ThePhaseCountsOfTheTwoFourLapRoutes
title: Signed path counts for the two four-lap routes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 134. Original B06 two-way relay, original numN_parts, and Paper 24 Supplement v1.5.
statement: Counts the phases at fixed endpoints without evaluating an input field.
-/
import Theorems.Thm_APFOccupant_the_ends_at_a_place_and_at_the_field_hold_for_contexts_of_any_number_of_held_rings_so_no_end_needs_two

set_option autoImplicit false
namespace Seeker.RouteCount134
open APFOccupant.AnyRings

/-- False travels in the positive coordinate direction; true travels in the negative. -/
private def axisWords : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (axisWords n).flatMap fun v => [false :: v, true :: v]

private def atPlus (n : Nat) := (axisWords 4).filter fun w => w.count false == n

private def weave : List Bool → List Bool → List Bool → List Bool
  | a::as', b::bs, c::cs => b :: c :: a :: weave as' bs cs
  | _, _, _ => []

/-- Four visits to each axis. Weave in the original tick order 1,2,0. -/
private def routes (p0 p1 p2 : Nat) (last : Bool) :=
  ((atPlus p0).filter (fun w => w.getLast? == some last)).flatMap fun a =>
    (atPlus p1).flatMap fun b => (atPlus p2).map fun c => weave a b c

/-- Relative phases in each local relay column are (1,1) and (i,-i). -/
private def phase (incoming : Bool) : List Bool → Nat
  | [] => 0
  | w :: ws =>
    ((if incoming then (if w then 3 else 1) else 0) + phase w ws) % 4

structure Counts where
  posR : Nat
  posI : Nat
  negR : Nat
  negI : Nat
  deriving DecidableEq, Repr

def counts (p0 p1 p2 : Nat) (last incoming : Bool) : Counts :=
  let words := (routes p0 p1 p2 last).map (phase incoming)
  ⟨words.count 0, words.count 1, words.count 2, words.count 3⟩

def convolve (a b : Counts) : Counts :=
  ⟨a.posR*b.posR+a.posI*b.negI+a.negR*b.negR+a.negI*b.posI,
   a.posR*b.posI+a.posI*b.posR+a.negR*b.negI+a.negI*b.negR,
   a.posR*b.negR+a.posI*b.posI+a.negR*b.posR+a.negI*b.negI,
   a.posR*b.negI+a.posI*b.negR+a.negR*b.posI+a.negI*b.posR⟩

def turn (a : Counts) : Counts := ⟨a.negI,a.posR,a.posI,a.negR⟩

def add (a b : Counts) : Counts :=
  ⟨a.posR+b.posR,a.posI+b.posI,a.negR+b.negR,a.negI+b.negI⟩

def census := add
  (convolve (counts 1 3 2 true false) (counts 4 3 3 false true))
  (turn (convolve (counts 1 3 2 true true) (counts 4 3 3 false false)))

/-- The signed relay amplitude for each whole-path census. -/
def total (c : Counts) : GaussianInt :=
  ⟨(c.posR : ℤ)-c.negR,(c.posI : ℤ)-c.negI⟩

/-- Opposite axial path terms first cancel. Pairs of negative real units are
TF+TT; pairs of negative imaginary units are FT+TT. The last cancellation
removes a TF against an FT. This normal form is a presentation of the tally. -/
def residualFT (c : Counts) : Nat :=
  (c.negI-c.posI)/2 - (c.negR-c.posR)/2

def residualTT (c : Counts) : Nat :=
  (c.negI-c.posI)/2 + (c.negR-c.posR)/2

def otherCensus := add
  (convolve (counts 2 1 3 false false) (counts 1 3 2 true true))
  (turn (convolve (counts 2 1 3 false true) (counts 1 3 2 true false)))

/-- Assign the residual diagonal contributions to the two original way labels. -/
def oriented (c : Counts) : WayN 1 → ℤ := fun w =>
  if w.2.2 then
    if w.2.1 then residualTT c else residualFT c
  else 0

end Seeker.RouteCount134
