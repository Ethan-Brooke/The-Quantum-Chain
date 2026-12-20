/-
APF Foundation Ledger — private research, Seeker 247
name: APFSeeker_the_native_hold_keeps_the_enabling_cells_over_two_first_ring_knocks
title: The two actual first-ring knocks preserve the enabling cells and the literal book
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Past245 and Read246.
statement: The two actual first-ring knocks preserve the enabling cells and the literal book. Original world supplied. Sign calibration tested separately.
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

theorem twoSteps (s : Room) :
    Executes step twiceHere s (after 0 (after 0 s)) ∧ charge twiceHere ⊆ keys := by
  refine ⟨(executes_append step _ _ _ _).mpr
    ⟨_,Knock132.nativeRuns 0 s,Knock132.nativeRuns 0 (after 0 s)⟩,?_⟩
  rw [twiceHere,charge_append]
  exact Finset.union_subset (Knock132.nativeCost 0) (Knock132.nativeCost 0)

theorem saved (s : Room) : (later s).2.1 = (captured s).2.1 := by
  have k : ∀ m : Memory, (Knock132.afterMem 0 m).1 = m.1 := by
    intro m
    funext i
    fin_cases i <;> rfl
  simp only [later,after,k]

theorem observeIff (s : Room) (i : Fin 2) :
    Executes step (observe i) s s ↔ value (s.2.1 i) = true := by
  constructor
  · rintro ⟨_,a,_⟩
    exact a.1
  · intro h
    exact ⟨s,⟨h,rfl⟩,rfl⟩

end Seeker.Timing247
