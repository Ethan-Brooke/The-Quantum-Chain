/-
APF Foundation Ledger — private research, Seeker 247
name: APFSeeker_the_early_and_late_guards_are_complementary_on_one_native_history
title: The two native positive guards on the actual execution are complementary
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Past245 and Read246.
statement: The two native positive guards on the actual execution are complementary. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_native_capture_keeps_the_first_ring_twice_and_registers_the_initial_sign
import Theorems.Thm_APFSeeker_the_native_hold_keeps_the_enabling_cells_over_two_first_ring_knocks

set_option autoImplicit false

namespace Seeker.Timing247

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD rev J)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord after)
open APFSib.JointSheets
open Seeker.Sheet222 (joint eqSign)
open Seeker.Test231 (twice testWord checked finish)
open Seeker.Homes223 (toJ toN)
open Seeker.Read246
open APFTwoG.TwoWays (firstOpen jcmul)
open LawsOfForm APFOccupant.AnyRings APFOccupant.RingWords
open APFMark.Inside (Wire twoModulators runWire drawCell readsCell firstOf secondOf signZ)

theorem startAt (s t : Room) (a : Executes step (Return.pass Return.order) s t)
    (c : charge (Return.pass Return.order) = ∅) (keep : t.1 = s.1) (h : stable t) :
    Executes step onset s (changed catchWire t) ∧ charge onset ⊆ keys ∧
    (changed catchWire t).1 = s.1 ∧ stable (changed catchWire t) ∧
    (∀ i, context89 (changed catchWire t).2 i = context89 (t).2 0) ∧
    value ((changed catchWire t).2.1 0) = agrees t ∧ value ((changed catchWire t).2.1 1) = !(agrees t) := by
  have k := wireRun catchWire t
  have e := (executes_append step (Return.pass Return.order) (useWire catchWire) s
    (changed catchWire t)).mpr ⟨t,a,k.1⟩
  refine ⟨e,?_,keep,catching t h⟩
  rw [onset,charge_append,c,Finset.empty_union]
  exact k.2

theorem enter (s : Room) :
    Executes step onset s (captured s) ∧ charge onset ⊆ keys ∧
    (captured s).1 = s.1 ∧ stable (captured s) ∧
    (∀ i, context89 (captured s).2 i = context89 (Return.settled s).2 0) ∧
    value ((captured s).2.1 0) = tag s ∧ value ((captured s).2.1 1) = !(tag s) := by
  have pre := Return.pairRun Return.order s
  exact startAt s (Return.settled s) pre.1 pre.2.1 pre.2.2.1 (Raw243.before 0 s).2.2.2.1

theorem guards (t : Room) (b : Bool) (v : value (t.2.1 0) = b)
    (n : value (t.2.1 1) = (!b)) :
    (Executes step (observe 0) t t ↔ b = true) ∧
    (Executes step (observe 1) (after 0 (after 0 t)) (after 0 (after 0 t)) ↔ b = false) := by
  have k : ∀ m : Memory, (Knock132.afterMem 0 m).1 = m.1 := by
    intro m
    funext i
    fin_cases i <;> rfl
  have l : ∀ x y : Bool, x = y → (x = true ↔ y = true) := by decide
  have r : ∀ x y : Bool, x = (!y) → (x = true ↔ y = false) := by decide
  have z : (after 0 (after 0 t)).2.1 = t.2.1 :=
    (k (after 0 t).2).trans (k t.2)
  have p : value ((after 0 (after 0 t)).2.1 1) = (!b) :=
    (congrArg (fun w => value (w 1)) z).trans n
  exact ⟨(observeIff t 0).trans (l _ _ v),
    (observeIff (after 0 (after 0 t)) 1).trans (r _ _ p)⟩

end Seeker.Timing247
