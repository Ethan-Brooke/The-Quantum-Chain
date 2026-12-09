/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-08; not gated, not reviewed)
name: APFOne_OneAtAPlaceAndNoughtElsewhereLinksTurnedToGoWithATurnAtEachPlaceAndAListOfStepsWithNoMaking
title: One at a place and nought elsewhere; links turned on every axis to go with a turn at each place; and a list of the world's own steps with no making
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 16:36 Pacific: "we need to derive these answers",
 after call 53 (Sib's 260: a place's complex unit from its links, not from the occupant's knock) was put to him.
 Sib's turnAtEach and turnLinks (a turn at each place and the links that go with it, with her theorem that the
 tick through turned links carries the turned field). Row 492: the world's own steps.
status: SUPPLIED definitions. Nothing is derived from the inputs.
statement: in words.
 1. dotAt q: one quarter turn at the place q, nought at every other place.
 2. linksTurned g L: the links L turned on every axis to go with the turn g at each place (Sib's turnLinks).
 3. Unmade l: every step of the list is a tick, the common knock, or the occupant's knock at some place.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_AWaysCarryingThroughAnyLinksTheWorldsOwnStepsTickMakingCommonKnockAndTheOccupantsKnockTheirRunAndTheNumberHeldAloneRunAndReadThere

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.AWaysCarrying

namespace APFOne.KnockAsTurn

/-- 1. One at a place, nought elsewhere. -/
def dotAt (q : V3) : V3 → ZMod 4 := fun p => if p.x = q.x ∧ p.y = q.y ∧ p.z = q.z then 1 else 0

/-- 2. Links turned on every axis to go with a turn at each place. -/
def linksTurned (g : V3 → ZMod 4) (L : Fin 3 → V3 → ZMod 4) : Fin 3 → V3 → ZMod 4 :=
  fun k => turnLinks k g (L k)

/-- 3. A list of the world's own steps with no making. -/
def Unmade (l : List WorldStep) : Prop :=
  ∀ st ∈ l, (∃ k, st = WorldStep.tick k) ∨ st = WorldStep.knock ∨ ∃ q, st = WorldStep.knockAt q

end APFOne.KnockAsTurn
