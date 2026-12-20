/-
APF Foundation Ledger — private research, Seeker 249
name: APFSeeker_a_diagonal_corner_with_two_missing_neighbors_cannot_follow_a_native_tick
title: Both unit signs at the exposed corner rule out a last native tick
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, APFOne.Agree, Timing247 and Origin248.
statement: Both unit signs at the exposed corner rule out a last native tick. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoSignsOfAnExposedCorner
import Theorems.Thm_APFSeeker_one_common_row_match_holds_exactly_at_a_diagonal_gain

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

open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond swapJ)
open APFPaper6.MarkGrid (tickField ahead behind)
/-- Adapt the exposed-corner argument in Origin248 to the two nonzero
components required by a literal row match. -/
theorem diagonalAt (x : D) (i : Bool) :
    diagonal (inlet (packetAt (output x) i)) := by
  constructor
  · unfold output
    rw [(rows _ _ i).1]
    rcases x with ⟨a,b⟩
    cases i <;> cases a <;> cases b <;> simp [bothUnit,signZ]
  · intro a
    unfold packetAt
    rw [scalarInlet]
    obtain ⟨u,v⟩ := (Origin248.inletExposed i).2 a
    simp [CornerScalar.field,u,v,CornerScalar.joint,CornerScalar.num,zeroJ,TwoWays.cmul]

theorem undoTurn (F : JField) (h : diagonal (turnField F)) : diagonal F := by
  have zero (j : Joint2) (u : turnJ j = zeroJ) : j = zeroJ := by
    simp [turnJ,turnInPlace,uTurn,qmul,Prod.ext_iff,Num4.ext_iff,zeroJ] at u ⊢
    tauto
  obtain ⟨a,b⟩ := h
  constructor
  · simp only [turnField,turnJ,turnInPlace,uTurn,qmul,bothUnit] at a ⊢
    omega
  · exact fun k => ⟨zero _ (b k).1,zero _ (b k).2⟩

theorem edgeParity (p : V3) (a : Fin 3) (f : V3 → Num4)
    (h : bothUnit (tickField a f p).r (tickField a f p).x)
    (blank : tickField a f (behind a (behind a p)) = ⟨0,0,0,0⟩) : False := by
  have e : ahead a (behind a (behind a p)) = behind a p := by
    fin_cases a <;> simp [ahead,behind]
  have y := congrArg Num4.y blank
  have z := congrArg Num4.z blank
  simp only [bothUnit,tickField,MarkWorld.relay,e] at y z h
  omega

theorem noLastTick (a : Fin 3) (F : JField) :
    (¬ diagonal (tickFirst a F)) ∧ (¬ diagonal (tickSecond a F)) := by
  constructor
  · rintro ⟨h,z⟩
    exact edgeParity site a (fun p => (swapJ (F p bottom)).1) h
      (congrArg (fun j => (swapJ j).1) (z a).1)
  · rintro ⟨h,z⟩
    exact edgeParity bottom a (fun q => (F site q).1) h
      (congrArg Prod.fst (z a).2)

end Seeker.Contact249
