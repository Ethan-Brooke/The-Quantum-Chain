/-
APF Foundation Ledger — private research, Seeker 249
name: APFSeeker_the_two_opposite_field_rows_read_the_sign_with_one_common_gain
title: The incoming field relates the two opposite rows without a writer premise
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, APFOne.Agree, Timing247 and Origin248.
statement: The incoming field relates the two opposite rows without a writer premise. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoPointwiseComparisonsBeforeTheSameWriter

set_option autoImplicit false

namespace Seeker.Contact249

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

open Seeker.Origin248 (bottom entrance)
open Seeker.Raw243 (headings)
open Seeker.Knock132 (heldAfter nativeRuns nativeCost)
open Seeker.Source241 (actualTurn opposed alive)
open Seeker.Five097 (canonical97)

/-- At the two extreme cells the first complex component is the one
used by the contact. The remaining half of the row is a quarter turn. -/
theorem primitiveRows (i : Bool) :
    (inlet (factors i i) site bottom).1 =
      (if i then ⟨-1,0,0,1⟩ else ⟨1,0,0,-1⟩) ∧
    (inlet (factors i i) site topCorner).1 = ⟨-1,0,0,-1⟩ := by
  cases i <;> exact ⟨rfl,rfl⟩

theorem rows (a b : ℤ) (i : Bool) :
    (inlet (packetAt (a,b) i) site bottom).1 =
      (if i then ⟨-a,-b,-b,a⟩ else ⟨a,b,b,-a⟩) ∧
    (inlet (packetAt (a,b) i) site topCorner).1 = ⟨-a,-b,b,-a⟩ := by
  unfold packetAt
  rw [scalarInlet]
  simp only [CornerScalar.field,CornerScalar.joint,(primitiveRows i).1,(primitiveRows i).2]
  cases i <;> simp [CornerScalar.num,TwoWays.cmul]

theorem good (g : ℤ × ℤ) (i : Bool) (nz : g ≠ (0,0)) :
    opposed (packetAt g i) ∧ alive (packetAt g i) := by
  rcases g with ⟨a,b⟩
  cases i <;> simp [opposed,alive,packetAt,CornerScalar.joint,CornerScalar.num,
    factors,pairOf,TwoWays.cmul] at nz ⊢ <;> tauto

end Seeker.Contact249
