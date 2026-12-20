/-
APF Foundation Ledger — private research, Seeker 265
name: APFSeeker_every_actual_serving_finish_can_serve_again_under_the_original_word
title: Every serving finish can execute the original service again with the same complete continuation profile
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Fork240, Source242, Home263 and Order264.
statement: Every serving finish can execute the original service again with the same complete continuation profile. Supplied original world and source. The source and the two approach lengths are given.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_SummingTwoFieldsAtACommonNativeWord

set_option autoImplicit false

namespace Seeker.Next265

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)

open Seeker.Derivation (zeroGain)

theorem reuse (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (go : Executes step Coupling.trial x y) :
    InClass C gTwo y sameWord.val ∧ history C hr y Coupling.trial (ready y) keys 3 ∧
    written y = state zeroGain y ∧ InClass C gTwo (ready y) = InClass C gTwo y := by
  have clocks : Match128.six y = Orbit101.room101 2 y :=
    (Lineage091.sixRuns91 _ _).1.mp (Run128.sixRun y)
  have f := Home100.captureTwo (x := x) (y := y) go
  rw [← clocks] at f
  obtain ⟨ad,h,_⟩ := Source241.fullRun C hc hr y f.1
  have e : written y = state zeroGain y := f.2.symm
  have reset : ready y = ServingMotion.finish (state zeroGain y) :=
    congrArg ServingMotion.finish e
  rw [reset] at h ⊢
  exact ⟨ad,h,e,Reuse116.afterKeeper C go zeroGain (by decide)⟩

theorem bill (n : ℕ) (p : Word Fr gTwo gTwo) (e : charge p = keys) :
    charge (p.append (copies n)) = keys := by
  induction n with
  | zero => simpa only [copies,Word.append_nil] using e
  | succ n ih =>
    rw [copies,← Word.append_assoc,charge_append,ih,Coupling.cost.2.1,Finset.union_idempotent]

end Seeker.Next265
