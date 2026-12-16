/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_every_reached_second_way_is_a_sequence_of_ticks_from_a_single_column
title: All original words preserve descent of the second way from a single source column even when the first way travels
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: All original words preserve descent of the second way from a single source column even when the first way travels. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheFirstRowRepeatedForComparison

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

open Seeker.Coupling (height neighbors)
open APFPaper6.MarkGrid (ahead behind)
open APFPaper6.TwoWaysGrid (tickFirst swapJ madeFirstF madeSecondF onlyAtJ)
open APFPaper6.MarkGrid (tickField)
open APFPaper6.MarkWorld (relay)

theorem transport (P : JField → JField)
    (off : ∀ F, solo F → solo (P F))
    (comm : ∀ k F, P (tickSecond k F) = tickSecond k (P F))
    {j : Fin 3} {F : JField} (s : Seeded j F) : Seeded j (P F) := by
  induction s with
  | seed k z => exact .seed k (off _ z)
  | tick _ ih => rw [comm]; exact .tick ih

theorem firstStep {j : Fin 3} {F : JField} (s : Seeded j F) (k : Fin 3) : Seeded j (tickFirst k F) := by
  refine transport (tickFirst k) ?_ (ticks k) s
  rintro G ⟨q,z⟩
  exact ⟨q,fun p v n => by simp [tickFirst,tickField,swapJ,z _ _ n,zeroJ,relay]⟩

theorem filterStep {j : Fin 3} {F : JField} (s : Seeded j F) (p : V3) (b : Bool) :
    Seeded j (madeFirstF p b F) := by
  refine transport (madeFirstF p b) ?_ ?_ s
  · rintro G ⟨q,z⟩
    refine ⟨q,?_⟩
    intro r v n
    cases b <;> simp [madeFirstF,z _ _ n,zeroJ,TwoWays.gainFirst]
  · intro k G
    funext r v
    by_cases d : r = p <;> cases b <;>
      simp [madeFirstF,d,TwoWays.gainFirst,tickSecond,tickField,relay,zeroJ]

theorem turnStep {j : Fin 3} {F : JField} (s : Seeded j F) : Seeded j (turnField F) := by
  refine transport turnField ?_ turnTick s
  rintro G ⟨q,z⟩
  exact ⟨q,fun p v n => by simp [turnField,z _ _ n,turnJ,turn_eq,zeroJ]⟩

theorem projectStep {j : Fin 3} {F : JField} (s : Seeded j F) : Seeded j (twinRaw F) := by
  refine transport twinRaw ?_ ?_ s
  · rintro G ⟨q,z⟩
    exact ⟨q,fun p v n => by simp [twinRaw,z _ _ n,zeroJ]⟩
  · intro k G
    funext r v
    by_cases d : r = site <;> simp [twinRaw,d,tickSecond,tickField,relay,zeroJ]

theorem invariant {g h : Ctx} (f : Fr g h) (x : St g) (s : Seeded g.1.2 x.1.2) :
    Seeded h.1.2 (act f x).1.2 := by
  cases f with
  | marks _ _ => exact s
  | knockBoth _ => exact turnStep s
  | grid _ f =>
    cases f with
    | rd _ _ _ => exact s
    | rdPair _ _ => exact s
    | mk w p b =>
      cases w
      · obtain ⟨q,_,z,_⟩ := secondReset p b x.1.2
        exact .seed _ ⟨q,z⟩
      · exact filterStep s _ _
    | mkPair p b =>
      apply Seeded.seed
      refine ⟨p,?_⟩
      intro r v n
      change onlyAtJ p p _ r v = zeroJ
      simp [onlyAtJ,n]
    | tick1 => exact firstStep s _
    | tick2 => exact .tick s

theorem anyRun {g h : Ctx} {x : St g} {y : St h} (w : Word Fr g h)
    (e : Executes step w x y) (s : Seeded g.1.2 x.1.2) : Seeded h.1.2 y.1.2 := by
  induction w with
  | nil _ => cases e; exact s
  | cons f _ ih =>
    obtain ⟨_,⟨_,rfl⟩,tail⟩ := e
    exact ih tail (invariant f _ s)

theorem base : Seeded 0 served.1.2 := by
  rw [ground]
  exact .seed _ ⟨site,fun p v n => by simp [impulse,onlyAtJ,n]⟩

end

end Seeker.Mark216
