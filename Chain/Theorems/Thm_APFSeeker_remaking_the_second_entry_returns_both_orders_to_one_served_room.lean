/-
APF Foundation Ledger — private research, Seeker 224
name: APFSeeker_remaking_the_second_entry_returns_both_orders_to_one_served_room
title: The same second make and reread return both complete histories to the fully registered served room
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, Homes223.
statement: The same second make and reread return both complete histories to the fully registered served room. The first registration is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_one_drive_and_the_late_probe_keep_the_whole_spent_union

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

theorem entryOpen (a tag : Bool) (m : Memory) :
    runs (Split146.make false) (finish a tag m) := by
  refine ⟨site,?_⟩
  change TwoWays.secondOpen true (turnField (normalized a m).1.2 site remote)
  rw [normalizedField,Split146.product]
  simp only [turnField,pairF,Split146.leftPacket,Split146.rightPacket,ite_true]
  exact Or.inl (Or.inr (by decide))

theorem remakeField (m : Memory) :
    TwoWaysGrid.madeSecondF remote true (turnField (endpoint m).1.2) =
      turnField (endpoint m).1.2 := by
  rw [Split146.product]
  funext p q
  by_cases hp : p = site <;> by_cases hq : q = remote <;>
    simp [TwoWaysGrid.madeSecondF,turnField,turnJ,turnInPlace,qmul,uTurn,pairF,
      Split146.leftPacket,Split146.rightPacket,hp,hq,TwoWays.gainSecond,
      MarkWorld.partOn,TwoWays.pairOf,TwoWays.cmul,TwoWaysGrid.zeroJ]

theorem fixed (tag : Bool) (m : Memory) :
    gain false (finish false tag m) = finish false tag m := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · have live := (finalBit false tag m).mpr rfl
    change Function.update (finish false tag m).1.1 (key false) true = _
    funext k
    by_cases e : k = key false
    · subst k
      rw [Function.update_self]
      exact live.symm
    · rw [Function.update_of_ne e]
  · change TwoWaysGrid.madeSecondF remote true (turnField (normalized false m).1.2) =
      turnField (normalized false m).1.2
    rw [otherFirst,remakeField]

theorem reunite (a tag : Bool) (m : Memory) :
    Executes step (Split146.get false) (finish a tag m) (finish false tag m) := by
  have on (d : Bool) := Split146.runGet (finish d tag m) false (entryOpen d tag m)
  have eq : gain false (finish true tag m) = gain false (finish false tag m) :=
    (sharp _ tag m (on true) (on false)).2.mpr
      (by rw [Split146.chargeGet]; exact Finset.mem_singleton_self _)
  cases a
  · have h := on false
    rw [fixed] at h
    exact h
  · have h := on true
    rw [eq,fixed] at h
    exact h

theorem complete (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b a tag : Bool) (m : Memory) :
    let x := FirstPairRecord.start site b m
    let w := (path a tag).append (Split146.get false)
    let y := finish false tag m
    y = turned tag (ready (endpoint m)) ∧
    Executes step w x y ∧ Homes223.full C hr y ∧ charge w = spent ∧
    (∀ ε, bill86 ε w = 6 * ε) ∧ (InClass C gTwo x ⟨gTwo,w⟩ ↔ 6 ≤ cap C gTwo) ∧
    ∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,w.append u⟩ ↔
      (∃ z, Executes step u y z) ∧ calibration gTwo (spent ∪ charge u) ≤ cap C gTwo := by
  intro x w y
  have ran : Executes step w x y :=
    (executes_append step (path a tag) (Split146.get false) x y).mpr
      ⟨_,(pathRun C hc hr b a tag m).1,reunite a tag m⟩
  have cost : charge w = spent := by
    change charge ((path a tag).append (Split146.get false)) = spent
    rw [charge_append,(paid a tag).1,Split146.chargeGet,sixth]
  refine ⟨?_,ran,(tasks C hr false tag m).2.2,cost,?_,?_,?_⟩
  · exact congrArg (fun s => turned tag (ready s)) (otherFirst m)
  · intro ε
    change ε * calibration gTwo (charge w) = _
    rw [cost,Split146.size,mul_comm]
  · change ((∃ z, Executes step w x z) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [cost,Split146.size,and_iff_right ⟨_,ran⟩]
  · intro t u
    rw [Close124.fitsAfter C w ran,cost]

end Seeker.First224
