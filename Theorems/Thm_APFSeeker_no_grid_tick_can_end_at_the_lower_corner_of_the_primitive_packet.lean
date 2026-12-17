/-
APF Foundation Ledger — private research, Seeker 248
name: APFSeeker_no_grid_tick_can_end_at_the_lower_corner_of_the_primitive_packet
title: The lower unit and the missing two-step neighbors exclude a last grid tick on either way
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Loader244 and Timing247.
statement: The lower unit and the missing two-step neighbors exclude a last grid tick on either way. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_ThePrimitiveCornerOfTheEarlierPacket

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

open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond swapJ)
open APFPaper6.MarkGrid (tickField ahead behind)
open Seeker.Source241 (unitPhase)

/-- One of the eight corners, with both outward neighbors absent
along every axis. Only these seven locations are used. -/
theorem inletExposed (i : Bool) : exposed (inlet (factors i i)) := by
  constructor
  · cases i
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · intro a
    fin_cases a <;> exact ⟨rfl,rfl⟩

theorem previousTurn (F : JField) (h : exposed (turnField F)) : exposed F := by
  have zero (j : Joint2) (u : turnJ j = zeroJ) : j = zeroJ := by
    simp [turnJ,turnInPlace,uTurn,qmul,Prod.ext_iff,Num4.ext_iff,zeroJ] at u ⊢
    tauto
  obtain ⟨a,b⟩ := h
  constructor
  · simp only [turnField,turnJ,turnInPlace,uTurn,qmul,unitPhase] at a ⊢
    omega
  · exact fun k => ⟨zero _ (b k).1,zero _ (b k).2⟩

theorem excludesLast (p : V3) (a : Fin 3) (f : V3 → Num4)
    (h : unitPhase (tickField a f p).r (tickField a f p).x)
    (blank : tickField a f (behind a (behind a p)) = ⟨0,0,0,0⟩) : False := by
  have e : ahead a (behind a (behind a p)) = behind a p := by
    fin_cases a <;> simp [ahead,behind]
  have y := congrArg Num4.y blank
  have z := congrArg Num4.z blank
  simp only [unitPhase,tickField,MarkWorld.relay,e] at y z h
  omega

theorem lastTick (a : Fin 3) (F : JField) :
    (¬ exposed (tickFirst a F)) ∧ (¬ exposed (tickSecond a F)) := by
  constructor
  · rintro ⟨h,z⟩
    exact excludesLast site a (fun p => (swapJ (F p bottom)).1) h
      (congrArg (fun j => (swapJ j).1) (z a).1)
  · rintro ⟨h,z⟩
    exact excludesLast bottom a (fun q => (F site q).1) h
      (congrArg Prod.fst (z a).2)

end Seeker.Origin248
