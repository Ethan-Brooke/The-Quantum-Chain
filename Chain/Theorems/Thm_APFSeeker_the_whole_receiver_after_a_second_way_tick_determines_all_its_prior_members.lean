/-
APF Foundation Ledger — private research, Seeker 200
name: APFSeeker_the_whole_receiver_after_a_second_way_tick_determines_all_its_prior_members
title: On the full state any second way tick and every lap of such ticks preserve the prior data injectively
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 199 and 145, the original pair book, native clocks and word grammar, APFOne.OneParity.
statement: On the full state any second way tick and every lap of such ticks preserve the prior data injectively. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheDiagonalVisitAndTheTwoServedHomesAroundOneMidpoint

set_option autoImplicit false

namespace Seeker.Clock200

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (gainPair madePairF)

theorem invertRow {F G : V3 → Num4} {k : Fin 3} (p : V3)
    (h : ∀ q, MarkGrid.tickField k F q = MarkGrid.tickField k G q) :
    F p = G p := by
  have a := congrArg Num4.r (h (ahead k p))
  have b := congrArg Num4.x (h (ahead k p))
  have c := congrArg Num4.y (h (behind k p))
  have d := congrArg Num4.z (h (behind k p))
  have l : behind k (ahead k p) = p := by fin_cases k <;> simp [ahead,behind]
  have r : ahead k (behind k p) = p := by fin_cases k <;> simp [ahead,behind]
  simp only [MarkGrid.tickField,l,r,MarkWorld.relay] at a b c d
  ext <;> omega

theorem wholeTick (k : Fin 3) : Function.Injective (tickSecond k) := by
  intro F G eq
  funext p q
  have e (v : V3) := congrFun (congrFun eq p) v
  exact Prod.ext (invertRow (F := fun v => (F p v).1) (G := fun v => (G p v).1)
    (k := k) q (fun v => congrArg Prod.fst (e v)))
    (invertRow (F := fun v => (F p v).2) (G := fun v => (G p v).2)
      (k := k) q (fun v => congrArg Prod.snd (e v)))

theorem wholeLap : Function.Injective right := by
  intro F G eq
  exact wholeTick 1 (wholeTick 2 (wholeTick 0 eq))

theorem afterTick {x y : Room} {u : St afterOne}
    (a : step gTwo afterOne (.grid _ (.tick2 (0,0))) x u)
    (b : step gTwo afterOne (.grid _ (.tick2 (0,0))) y u) : x = y := by
  have e : act (.grid _ (.tick2 (0,0))) x = act (.grid _ (.tick2 (0,0))) y :=
    a.2.symm.trans b.2
  have f : tickSecond 1 x.1.2 = tickSecond 1 y.1.2 := congrArg (fun s => s.1.2) e
  have marks := congrArg Prod.snd e
  exact Prod.ext (Prod.ext (congrArg (fun s => s.1.1) e) (wholeTick 1 f)) marks

theorem afterLap {x y : Room} (e : carry x (right x.1.2) = carry y (right y.1.2)) :
    x = y := by
  have f : right x.1.2 = right y.1.2 := congrArg (fun s => s.1.2) e
  have marks := congrArg Prod.snd e
  exact Prod.ext (Prod.ext (congrArg (fun s => s.1.1) e) (wholeLap f)) marks

end Seeker.Clock200
