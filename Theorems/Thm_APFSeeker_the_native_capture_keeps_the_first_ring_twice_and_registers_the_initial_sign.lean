/-
APF Foundation Ledger — private research, Seeker 247
name: APFSeeker_the_native_capture_keeps_the_first_ring_twice_and_registers_the_initial_sign
title: The comparison and two copies use only the original mark cells
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Past245 and Read246.
statement: The comparison and two copies use only the original mark cells. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoHeldSamplesAndAChoiceMadeByTheMarks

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

theorem wireRun (v : Wire twoModulators.dims) (s : Room) :
    Executes step (useWire v) s (changed v s) ∧ charge (useWire v) ⊆ keys := by
  refine ⟨⟨_,⟨trivial,rfl⟩,rfl⟩,?_⟩
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators v)) ∪ ∅ ⊆ keys
  rw [Finset.union_empty]
  exact Dispatch.wireCost v

theorem comparison (s : Room) :
    value (drawCell twoModulators.dims s.2 selectSign) = agrees s := by
  let a := (view s).1.1
  let b := (view s).2.1.1
  change (!(a || b) || !(!a || !b)) = (a == b)
  cases a <;> cases b <;> decide

theorem catchAt (s : Room) (i : Fin 2) :
    context89 (changed catchWire s).2 i = context89 s.2 0 := by
  have eq : (changed catchWire s).2.2 = (sharedAt s).2.2 := rfl
  unfold context89 readsCell firstOf secondOf
  rw [eq]
  exact duplicate s i


theorem catching (s : Room) (h : stable s) :
    stable (changed catchWire s) ∧
    (∀ i, context89 (changed catchWire s).2 i = context89 s.2 0) ∧
    value ((changed catchWire s).2.1 0) = agrees s ∧
    value ((changed catchWire s).2.1 1) = !(agrees s) := by
  refine ⟨?_,catchAt s,comparison s,congrArg Bool.not (comparison s)⟩
  intro i
  rw [catchAt]
  exact h 0

end Seeker.Timing247
