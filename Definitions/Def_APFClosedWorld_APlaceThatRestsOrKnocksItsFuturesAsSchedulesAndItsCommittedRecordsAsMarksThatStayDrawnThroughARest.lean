/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-06; not gated, not reviewed)
name: APFClosedWorld_APlaceThatRestsOrKnocksItsFuturesAsSchedulesAndItsCommittedRecordsAsMarksThatStayDrawnThroughARest
title: A place that rests or knocks at each step; its futures as schedules of rests and knocks; its committed
 records as marks that stay drawn through a rest; and two control worlds, one with an erasing step and one with a
 hidden component that steers the step
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Record 127 (2026-12-06 16:15): call 40 (I2 for phase D: the occupant of a context is the
 form its marks make) and call 42 (I4 as a reading). Record 122 and row 454 (a hold is the occupant's own step of
 re-entry, a run of knocks). Record 124 under call 33 (record 125): a kept record is a mark that stays drawn,
 said stretch by stretch (KeepsRecordOn, row 461). The Paper 5 Supplement v7.33, lines 1425 to 1449: the record
 functor Q from held continuations to committed record profiles, and the closed-world kernel dichotomy.
status: DEFINITIONS for phase D, step D2, of the restructure plan of 2026-12-06 13:24. Supplied world, not derived.
statement: in words.
 1. stepBy k p: the place's step on its pair: the knock when k is true, a rest (nothing moves) when false. Call
    40 is read here as: the occupant's own steps are re-entry (the knock) and rest, and nothing else.
 2. traj σ p t: the pair after t steps of the future σ (a schedule of knocks and rests) from the held pair p.
 3. outAt σ p i t: output i (false the first, true the second) along that future at step t.
 4. recordProfile p: the committed records of p: for each future σ, each step t at which σ rests, and each
    output i, whether output i keeps a record over the rest (stays drawn at t and t + 1). This is the
    Supplement's Q read at a place.
 5. Step3, step3, traj3, outAt3, recordProfile3: the control world with a third kind of step, erasing the pair.
 6. trajH, outAtH, recordProfileH: the control world with a hidden component that turns every step into a knock.
note: One place, two outputs. Many places, cost, the sum and space are not in the world. No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to
 K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper5_K2_AHoldIsARunOfKnocksTheKnockOnAPlacesTwoOutputsDoneSomeNumberOfTimes
import Definitions.Def_APFPaper5_K2_UnderCall33AKeptRecordOverAStretchIsAMarkThatStaysDrawnThroughTheStretch

set_option autoImplicit false

namespace APFClosedWorld.RestOrKnock

open APFPaper5.K2.RunOfKnocks
open APFPaper5.K2.KeptRecordOnAStretch

/-- The place's step on its pair: the knock (`true`) or a rest (`false`). -/
def stepBy (k : Bool) (p : Bool × Bool) : Bool × Bool := if k then knock p else p

/-- The pair after `t` steps of the future `σ` from the held pair `p`. -/
def traj (σ : Nat → Bool) (p : Bool × Bool) : Nat → Bool × Bool
  | 0 => p
  | t + 1 => stepBy (σ t) (traj σ p t)

/-- Output `i` (false: the first; true: the second) along the future `σ` at step `t`. -/
def outAt (σ : Nat → Bool) (p : Bool × Bool) (i : Bool) (t : Nat) : Bool :=
  if i then (traj σ p t).2 else (traj σ p t).1

/-- The committed records of the held pair `p` (the Supplement's `Q` at a place): along the future `σ`, at a step
`t` where `σ` rests, whether output `i` keeps a record over the rest. -/
def recordProfile (p : Bool × Bool) : (Nat → Bool) → Nat → Bool → Prop :=
  fun σ t i => σ t = false ∧ KeepsRecordOn (outAt σ p i) t (t + 2)

/-- Control world for call 40: a third kind of step besides rest and the knock. -/
inductive Step3 : Type
  | rest : Step3
  | knock : Step3
  | erase : Step3

/-- The three kinds of step on the pair; erasing sets both outputs unmarked. -/
def step3 : Step3 → Bool × Bool → Bool × Bool
  | .rest, p => p
  | .knock, p => APFPaper5.K2.RunOfKnocks.knock p
  | .erase, _ => (false, false)

/-- The pair after `t` steps of a future with three kinds of step. -/
def traj3 (σ : Nat → Step3) (p : Bool × Bool) : Nat → Bool × Bool
  | 0 => p
  | t + 1 => step3 (σ t) (traj3 σ p t)

/-- Output `i` along a future with three kinds of step. -/
def outAt3 (σ : Nat → Step3) (p : Bool × Bool) (i : Bool) (t : Nat) : Bool :=
  if i then (traj3 σ p t).2 else (traj3 σ p t).1

/-- Committed records in the world with three kinds of step. -/
def recordProfile3 (p : Bool × Bool) : (Nat → Step3) → Nat → Bool → Prop :=
  fun σ t i => σ t = .rest ∧ KeepsRecordOn (outAt3 σ p i) t (t + 2)

/-- Control world: a hidden component `x.1` that, when set, turns every scheduled step into a knock. -/
def trajH (σ : Nat → Bool) (x : Bool × (Bool × Bool)) : Nat → Bool × Bool
  | 0 => x.2
  | t + 1 => stepBy (σ t || x.1) (trajH σ x t)

/-- Output `i` in the hidden-component world. -/
def outAtH (σ : Nat → Bool) (x : Bool × (Bool × Bool)) (i : Bool) (t : Nat) : Bool :=
  if i then (trajH σ x t).2 else (trajH σ x t).1

/-- Committed records in the hidden-component world, read where the schedule rests. -/
def recordProfileH (x : Bool × (Bool × Bool)) : (Nat → Bool) → Nat → Bool → Prop :=
  fun σ t i => σ t = false ∧ KeepsRecordOn (outAtH σ x i) t (t + 2)

end APFClosedWorld.RestOrKnock
