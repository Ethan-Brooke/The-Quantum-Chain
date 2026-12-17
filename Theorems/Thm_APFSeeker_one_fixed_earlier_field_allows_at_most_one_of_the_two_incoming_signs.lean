/-
APF Foundation Ledger — private research, Seeker 248
name: APFSeeker_one_fixed_earlier_field_allows_at_most_one_of_the_two_incoming_signs
title: Equal earlier fields cannot lead to opposite exact entrances even by different words
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Loader244 and Timing247.
statement: Equal earlier fields cannot lead to opposite exact entrances even by different words. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheEarlierPreparationsOfTheTwoOppositeInputs

set_option autoImplicit false

namespace Seeker.Origin248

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

open Seeker.Timing247
open Seeker.Source242 (partner everyWord fragment)
open APFOne.FieldContinuation (Tree)

/-- Fixing a raw field and the two grid clocks fixes the sign at
any successful literal entrance, even allowing different words and marks. -/
theorem oneSign {g h : Ctx} {x : St g} {y : St h}
    (a : Word Fr g gTwo) (b : Word Fr h gTwo)
    (m n : Memory) (i j : Bool) (clock : g.1 = h.1) (grid : x.1.2 = y.1.2)
    (u : Executes step a x (entrance m i)) (v : Executes step b y (entrance n j)) : i = j := by
  have r := Loader244.oneInlet a b clock grid u v (factors i i) (factors j j)
    (oldControl i).2.2.1 (oldControl j).2.2.1 rfl rfl
  cases i <;> cases j
  · rfl
  · exact False.elim ((by unfold Loader244.relative; decide : ¬ Loader244.relative
      (factors false false).1 (factors true true).1) r)
  · exact False.elim ((by unfold Loader244.relative; decide : ¬ Loader244.relative
      (factors true true).1 (factors false false).1) r)
  · rfl

end Seeker.Origin248
