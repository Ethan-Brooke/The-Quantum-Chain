/-
APF Foundation Ledger — private research, Seeker 248
name: APFSeeker_ThePrimitiveCornerOfTheEarlierPacket
title: The lower corner and its missing partners in both coordinates of the old packet
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Loader244 and Timing247.
statement: The lower corner and its missing partners in both coordinates of the old packet. Original world supplied. Sign calibration tested separately.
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

open APFPaper6.TwoWaysGrid (JField zeroJ)
open APFPaper6.MarkGrid (behind)
open Seeker.Source241 (unitPhase)

def bottom : V3 := ⟨-1,-1,-1⟩

def exposed (F : JField) : Prop :=
  unitPhase (F site bottom).1.r (F site bottom).1.x ∧
    ∀ a : Fin 3, F (behind a (behind a site)) bottom = zeroJ ∧
      F site (behind a (behind a bottom)) = zeroJ

/-- Compare both real and imaginary parts so the test survives a common turn. -/
def earlierSign (F : JField) : Bool :=
  let z := F site bottom
  (z.1.r == z.2.r) && (z.1.x == z.2.x)

/-- Count the actual coupled fragments. The second component counts
all grid fragments including reads, writes and ticks. -/
def counts : {g h : Ctx} → Word Fr g h → ℕ × ℕ
  | _, _, .nil _ => (0,0)
  | _, _, .cons (.knockBoth _) w => ((counts w).1 + 1,(counts w).2)
  | _, _, .cons (.marks _ _) w => counts w
  | _, _, .cons (.grid _ _) w => ((counts w).1,(counts w).2 + 1)

def turns : ℕ → Word Fr gTwo gTwo
  | 0 => .nil _
  | n+1 => .cons (.knockBoth (0,0)) (turns n)

end Seeker.Origin248
