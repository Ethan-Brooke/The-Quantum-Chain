/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-07; not gated, not reviewed)
name: APFClosedWorld_UnderCalls44And45AsNamedHypothesesAPlaceWithKindsOfStepItsMarksReadAsVariablesAndTheOccupantsOwnStepsAsAStructure
title: Calls 44 and 45 as named hypotheses, not inputs: a place with kinds of step in a raw substrate; its marks
 read as variables (call 44); the occupant's own steps as a structure of the two clauses of way (a) (call 45);
 whether it can rest; its committed records; and the worlds of rows 464 and 466 and four control worlds as places
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Record 129 (2026-12-06 21:44): calls 44 to 47 as advised, with the wordings of the
 PROPOSED_DIFF for revision 2026-12-06.2. Record 130 (2026-12-07 06:49), on Sib's MSG 212 (the author's words to
 her seat, 2026-12-06 22:00): the install is held, and calls 44 and 45 are carried as named hypotheses in Lean, not
 as inputs. Call 44: "A distinction of a context is read as a variable of the primary algebra: its value at a
 potential state is the side of the distinction that state lies on. Which side is called marked renames the
 variable." Call 45, way (a): "The occupant's own steps are rest and the re-entry of its marks, and nothing but its
 marks steers them. A hold is the occupant's own step of re-entry." Rows 464 and 466 (HeldPlace; RestOrKnock).
status: DEFINITIONS for step 1 of the plan of MSG 212. Supplied structures; nothing here is an input.
statement: in words.
 1. Place X K: a raw substrate X, kinds of step K, the marks out : X → Bool × Bool, a step of each kind.
 2. run, outAt: the state, and output i, after t steps of a future σ (one kind of step at each step).
 3. Rests k, ReEnters k: a kind of step leaves the marks as they are, or knocks them, from every state.
 4. SteeredByMarks: what a step does to the marks is read off the marks alone (way (a), second clause).
 5. OccupantSteps: call 45, way (a), as a named hypothesis; its two fields are its two clauses, the first read
    step by step (each kind of step is a rest or a re-entry).
 6. CanRest: some kind of step is a rest. Not in the wording of way (a).
 7. EachStepAtEachStateRestsOrReenters: the first clause read state by state instead, for the controls.
 8. RestsAt, recordProfile: a step of a future at which the marks rest; a committed record is an output that
    stays drawn through such a step (row 466, read at a general place).
 9. ReadsMarksAsVariables out ρ: call 44 at a place, as a named hypothesis: the valuation ρ x reads output 1 as
    variable 0 and output 2 as variable 1. otherSide ρ n: the valuation with the other side of variable n called
    marked.
 10. Places: restOrKnockPlace (row 466's world), heldPlaceAsPlace (row 464's world); the controls erasingPlace
     (a third kind of step), steeredPlace (a hidden component steers the step), mixedPlace (each step rests or
     knocks state by state, steered by the marks alone, but one kind does both), knockOnlyPlace (no rest).
note: One place, two outputs. Many places, cost, the sum and space are not in the world. No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to
 K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFClosedWorld_AHeldPlaceItsTwoOutputsMovedByTheKnockAndTheirReadingsAtEveryStepAsItsContinuationProfile
import Definitions.Def_APFClosedWorld_APlaceThatRestsOrKnocksItsFuturesAsSchedulesAndItsCommittedRecordsAsMarksThatStayDrawnThroughARest

set_option autoImplicit false

namespace APFClosedWorld.Occupant

open APFPaper5.K2.RunOfKnocks
open APFPaper5.K2.KeptRecordOnAStretch

/-- A place in a raw substrate `X`: its marks (two outputs) and a step of each kind `k : K`. -/
structure Place (X K : Type) where
  out : X → Bool × Bool
  step : K → X → X

/-- The state after `t` steps of the future `σ` from `x`. -/
def Place.run {X K : Type} (P : Place X K) (σ : Nat → K) (x : X) : Nat → X
  | 0 => x
  | t + 1 => P.step (σ t) (Place.run P σ x t)

/-- Output `i` (false: the first; true: the second) after `t` steps of the future `σ` from `x`. -/
def Place.outAt {X K : Type} (P : Place X K) (σ : Nat → K) (x : X) (i : Bool) (t : Nat) : Bool :=
  if i then (P.out (P.run σ x t)).2 else (P.out (P.run σ x t)).1

/-- A kind of step is a rest: it leaves the marks as they are, from every state. -/
def Place.Rests {X K : Type} (P : Place X K) (k : K) : Prop :=
  ∀ x : X, P.out (P.step k x) = P.out x

/-- A kind of step is a re-entry: it knocks the marks, from every state. -/
def Place.ReEnters {X K : Type} (P : Place X K) (k : K) : Prop :=
  ∀ x : X, P.out (P.step k x) = knock (P.out x)

/-- Way (a), second clause: nothing but the marks steers the steps; what a step does to the marks is read off
the marks alone. -/
def Place.SteeredByMarks {X K : Type} (P : Place X K) : Prop :=
  ∀ (k : K) (x y : X), P.out x = P.out y → P.out (P.step k x) = P.out (P.step k y)

/-- **Call 45, way (a), as a named hypothesis.** "The occupant's own steps are rest and the re-entry of its marks,
and nothing but its marks steers them." The first clause is read step by step. -/
structure OccupantSteps {X K : Type} (P : Place X K) : Prop where
  rest_or_reentry : ∀ k : K, P.Rests k ∨ P.ReEnters k
  steered_by_marks : P.SteeredByMarks

/-- Some kind of step is a rest. The wording of way (a) does not say it. -/
def Place.CanRest {X K : Type} (P : Place X K) : Prop :=
  ∃ k : K, P.Rests k

/-- The first clause of way (a) read state by state: at each state, each step rests the marks or knocks them. -/
def Place.EachStepAtEachStateRestsOrReenters {X K : Type} (P : Place X K) : Prop :=
  ∀ (k : K) (x : X), P.out (P.step k x) = P.out x ∨ P.out (P.step k x) = knock (P.out x)

/-- Along the future `σ` from `x`, the marks rest at step `t`. -/
def Place.RestsAt {X K : Type} (P : Place X K) (σ : Nat → K) (x : X) (t : Nat) : Prop :=
  P.out (P.run σ x (t + 1)) = P.out (P.run σ x t)

/-- The committed records of the state `x` (row 466, at a general place): along `σ`, at a step `t` where the
marks rest, whether output `i` keeps a record over the rest. -/
def Place.recordProfile {X K : Type} (P : Place X K) (x : X) : (Nat → K) → Nat → Bool → Prop :=
  fun σ t i => P.RestsAt σ x t ∧ KeepsRecordOn (P.outAt σ x i) t (t + 2)

/-- **Call 44 at a place, as a named hypothesis.** The valuation `ρ x` reads the first output as variable 0
and the second as variable 1: each distinction's value at a state is the side that state lies on. -/
structure ReadsMarksAsVariables {X : Type} (out : X → Bool × Bool) (ρ : X → Nat → Bool) : Prop where
  first : ∀ x : X, ρ x 0 = (out x).1
  second : ∀ x : X, ρ x 1 = (out x).2

/-- Call 44's last sentence: the valuation with the other side of variable `n` called marked. -/
def otherSide (ρ : Nat → Bool) (n : Nat) : Nat → Bool :=
  fun m => if m = n then !ρ m else ρ m

/-- Row 466's world as a place: the pair itself, and two kinds of step, rest (`false`) and the knock (`true`). -/
def restOrKnockPlace : Place (Bool × Bool) Bool where
  out := id
  step := APFClosedWorld.RestOrKnock.stepBy

/-- Row 464's world as a place: a held place, with one kind of step, the knock. -/
def heldPlaceAsPlace {X : Type} (P : APFClosedWorld.HeldPlace X) : Place X Unit where
  out := P.out
  step := fun _ => P.step

/-- Control: a third kind of step, erasing (row 466's `Step3`). -/
def erasingPlace : Place (Bool × Bool) APFClosedWorld.RestOrKnock.Step3 where
  out := id
  step := APFClosedWorld.RestOrKnock.step3

/-- Control: a hidden component that, when set, turns every step into a knock (row 466's hidden world). -/
def steeredPlace : Place (Bool × (Bool × Bool)) Bool where
  out := fun x => x.2
  step := fun k x => (x.1, APFClosedWorld.RestOrKnock.stepBy (k || x.1) x.2)

/-- A step that knocks one pair and rests the other three. -/
def mixedStep (p : Bool × Bool) : Bool × Bool :=
  if p = (false, true) then knock p else p

/-- Control: each step rests or knocks the marks at each state, and the marks alone steer it, but one kind of
step rests at some states and knocks at others. -/
def mixedPlace : Place (Bool × Bool) Bool where
  out := id
  step := fun k p => if k then knock p else mixedStep p

/-- Control: one kind of step, the knock; no rest. -/
def knockOnlyPlace : Place (Bool × Bool) Unit where
  out := id
  step := fun _ => knock

end APFClosedWorld.Occupant
