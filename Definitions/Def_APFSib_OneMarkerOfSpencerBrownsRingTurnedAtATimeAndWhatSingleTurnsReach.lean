/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-06; not gated, not reviewed)
name: APFSib_OneMarkerOfSpencerBrownsRingTurnedAtATimeAndWhatSingleTurnsReach
title: One marker of Spencer-Brown's ring turned at a time, and what single turns reach
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-06 07:57 Pacific: "Unsettled states", to this seat's Next line:
 check whether its results of 5 December on states that are not settled hold in every order of settling.
 A direction; not a ruling. The archive's eightStep is used as it stands.
status: SUPPLIED definitions, of this seat's. Nothing is derived from the inputs.
statement: in words. A marker is unsettled where the step would turn it.
 1. TurnsOne: one unsettled marker takes the value the step gives it; every other marker stays as it is.
 2. ReachedByTurns: what a state comes to by any number of such single turns, none among them.
note: A single turn is the strictest order of settling: nothing turns together. This seat's TurnsSome of
 this morning allows any set at a time; a single turn is one of its moves. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_LawsOfForm_Modulator
import Mathlib.Logic.Relation
import Mathlib.Logic.Function.Basic

set_option autoImplicit false

namespace APFSib.SingleTurns

open LawsOfForm

/-- 1. One unsettled marker turned, the rest as they are. -/
def TurnsOne (a : Bool) (s s' : Fin 8 → Bool) : Prop :=
  ∃ i, eightStep a s i ≠ s i ∧ s' = Function.update s i (eightStep a s i)

/-- 2. What single turns reach. -/
def ReachedByTurns (a : Bool) (s e : Fin 8 → Bool) : Prop :=
  Relation.ReflTransGen (TurnsOne a) s e

end APFSib.SingleTurns
