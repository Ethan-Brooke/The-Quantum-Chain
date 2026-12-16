/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_TheFirstRowRepeatedForComparison
title: An auxiliary projection of the first row for testing whether a second row can mask the first
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: An auxiliary projection of the first row for testing whether a second row can mask the first. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_reached_field_agreeing_with_the_six_tick_flight_off_home_has_the_same_lower_home_entry

set_option autoImplicit false

namespace Seeker.Mark216
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond)
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete home)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Prepare150 (atPhase reached knocks nextPhase)
open Seeker.Lineage091 (move91 flightWord91)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open Seeker.Return215 APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

def solo (F : JField) : Prop :=
  ∃ q : V3, ∀ p v, v ≠ q → F p v = zeroJ

inductive Seeded : Fin 3 → JField → Prop
  | seed {F} (k : Fin 3) : solo F → Seeded k F
  | tick {F} {k : Fin 3} : Seeded k F → Seeded (k+1) (tickSecond (k+1) F)

def twinRaw (F : JField) : JField := fun p q =>
  if p = site then ((F p q).1,(F p q).1) else zeroJ

def compareRow (d : ℂ) (X : Wave) : Wave :=
  fun p q => (d • (X p q).1,d • (X p q).1)

end

end Seeker.Mark216
