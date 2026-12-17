/-
APF Foundation Ledger — private research, Seeker 224
name: APFSeeker_the_first_way_projection_already_gives_the_exact_product
title: The first projection at the original home suffices for the full registered product
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, Homes223.
statement: The first projection at the original home suffices for the full registered product. The first registration is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheFirstWayEntryAndOneCommonTurn

set_option autoImplicit false

namespace Seeker.First224

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFMark.Inside (twoModulators sideAt)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (pairF JField)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (whereAt endpoint spent)
open Seeker.Knock132 (afterMem nativeWord after)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFSib.JointSheets

open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.Homes223 (ready setup turned kick)
open Seeker.Split146 (pre gain key packetKey)
open Seeker.TwoHomes145 (extra)

open APFPaper6.TwoWaysGrid (zeroJ tickFirst madeFirstF)
open Seeker.Split146 (lapField)

theorem tickOff (f : JField) (q : V3) (h : ∀ p, f p q = zeroJ) (i : Fin 3) :
    ∀ p, tickFirst i f p q = zeroJ := by
  intro p
  simp only [tickFirst, MarkGrid.tickField, h]
  rfl

theorem blankColumn (m : Memory) (q : V3) (h : q ≠ remote) :
    ∀ p, (pre m).1.2 p q = zeroJ := by
  have start : ∀ p, (TwoHomes145.closed m).1.2 p q = zeroJ := by
    intro p
    change TwoWaysGrid.onlyAtJ remote remote (TwoWaysGrid.gainPair false
      ((TwoHomes145.arrived (Seeker.Derivation.flatFinish m)).1.2 remote remote)) p q = _
    simp [TwoWaysGrid.onlyAtJ,h]
  have lap (f : JField) (z : ∀ p, f p q = zeroJ) : ∀ p, lapField f p q = zeroJ :=
    tickOff _ q (tickOff _ q (tickOff f q z 1) 2) 0
  exact lap _ (lap _ start)

theorem collapse (f : JField) (live : f site remote = Split146.joint)
    (off : ∀ q, q ≠ remote → ∀ p, f p q = zeroJ) :
    madeFirstF site true f = pairF Split146.leftPacket Split146.rightPacket := by
  funext p q
  by_cases h : q = remote
  · subst q
    by_cases e : p = site <;> simp [madeFirstF,TwoWays.gainFirst,live,
      Split146.joint,pairF,Split146.leftPacket,Split146.rightPacket,
      TwoWays.pairOf,TwoWays.cmul,zeroJ,e]
  · by_cases e : p = site <;> simp [madeFirstF,TwoWays.gainFirst,off q h,
      pairF,Split146.leftPacket,Split146.rightPacket,TwoWays.pairOf,TwoWays.cmul,zeroJ,e,h]

theorem direct (m : Memory) :
    (cut true m).1.2 = (endpoint m).1.2 :=
  (collapse _ (Split146.corner m) (blankColumn m)).trans (Split146.product m).symm

theorem project (x : Room) : gain true (gain true x) = gain true x := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · funext k
    change Function.update (Function.update x.1.1 (key true) true) (key true) true k =
      Function.update x.1.1 (key true) true k
    by_cases h : k = key true <;> simp [Function.update,h]
  · funext p q
    change madeFirstF site true (madeFirstF site true x.1.2) p q =
      madeFirstF site true x.1.2 p q
    by_cases h : p = site <;> simp [madeFirstF,h,TwoWays.gainFirst]

theorem repeatFirst (m : Memory) : normalized true m = cut true m := project _

theorem otherFirst (m : Memory) : normalized false m = endpoint m :=
  Split146.projectionsCommute _

theorem normalizedField (a : Bool) (m : Memory) :
    (normalized a m).1.2 = (endpoint m).1.2 := by
  cases a
  · rw [otherFirst]
  · rw [repeatFirst,direct]

theorem available (m : Memory) (a : Bool) :
    Executes step (Split146.get true) (cut a m) (normalized a m) := by
  apply Split146.runGet
  cases a
  · exact (Split146.guardBoth m false).2
  · refine ⟨remote,?_⟩
    change TwoWays.firstOpen true ((cut true m).1.2 site remote)
    rw [direct,Split146.product]
    simp only [pairF,Split146.leftPacket,Split146.rightPacket,ite_true]
    change (⟨32,0,0,0⟩ : Num4) ≠ ⟨0,0,0,0⟩
    decide

end Seeker.First224
