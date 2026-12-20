/-
APF Foundation Ledger — private research, Seeker 249
name: APFSeeker_every_word_to_a_matched_blank_input_already_has_the_diagonal_reference
title: Every earlier cut already has both signs up to a common turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, APFOne.Agree, Timing247 and Origin248.
statement: Every earlier cut already has both signs up to a common turn. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_diagonal_corner_with_two_missing_neighbors_cannot_follow_a_native_tick
import Theorems.Thm_APFSeeker_the_first_comparison_fixes_a_unique_gain_and_the_second_decides_the_timing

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

open Seeker.Origin248 (counts earlierSign signTurns)

/-- Backward induction as in Origin248, keeping the two odd components
instead of one nonzero component. -/

theorem priorDiagonal {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (run : Executes step w x y) (blank : ∀ r, y.1.1 r = false) (cornerAt : diagonal y.1.2) :
    diagonal x.1.2 ∧ (counts w).2 = 0 ∧
      (turnField^[(counts w).1]) x.1.2 = y.1.2 := by
  induction w with
  | nil => cases run; exact ⟨cornerAt,rfl,rfl⟩
  | @cons g h k f w ih =>
    have clean : ∀ r, (Sum.inl r : Rec gTwo) ∉ keptFrag gTwo g h f := by
      intro r used
      have yes := (First224.bookLaw _ run r).mpr (Or.inr (Finset.mem_union_left _ used))
      rw [blank] at yes
      contradiction
    obtain ⟨_,⟨_,rfl⟩,tail⟩ := run
    obtain ⟨atCut,steps,turn⟩ := ih tail blank cornerAt
    cases f with
    | marks =>
      rw [counts]
      exact ⟨atCut,steps,turn⟩
    | knockBoth => exact ⟨undoTurn _ atCut,steps,turn⟩
    | @grid c c' m f =>
      have none (r : TiedGrid.Rc) (key : r ∈ TiedGrid.kf f) : False :=
        clean r (Finset.mem_map.mpr ⟨r,key,rfl⟩)
      cases f with
      | tick1 => exact ((noLastTick (c.1+1) x.1.2).1 atCut).elim
      | tick2 => exact ((noLastTick (c.2+1) x.1.2).2 atCut).elim
      | rd b p s | mk b p s =>
        exact (none (TiedGrid.wayRec b c p s) (Finset.mem_singleton_self _)).elim
      | rdPair p s | mkPair p s =>
        exact (none (TiedGrid.pairRec c p s) (Finset.mem_singleton_self _)).elim


theorem beforeContact {c : Ctx} {s : St c} {g : ℤ × ℤ} {m : Memory} {i : Bool}
    (w : Word Fr c gTwo) (a : Executes step w s (startAtGain g m i))
    (lo : Agree (0,0) site bottom (startRow (startAtGain g m i))) :
    diagonal s.1.2 ∧ (counts w).2 = 0 ∧
    (turnField^[(counts w).1]) s.1.2 = inlet (packetAt g i) ∧ earlierSign s.1.2 = i := by
  obtain ⟨x,rfl⟩ : ∃ x, g = output x := ⟨_,(calibrated g m i).1.mp lo⟩
  obtain ⟨k,r,u⟩ := priorDiagonal w a (fun _ => rfl) (diagonalAt x i)
  change (turnField^[(counts w).1]) s.1.2 = inlet (packetAt (output x) i) at u
  refine ⟨k,r,u,?_⟩
  rw [← signTurns (counts w).1 s.1.2,u]
  unfold packetAt
  rw [scalarInlet]
  rcases x with ⟨b,d⟩
  cases b <;> cases d <;> cases i <;> rfl

theorem noPrimitiveSource (m t : Memory) (j i : Bool) (g : ℤ × ℤ) (w : W)
    (a : Executes step w (entrance t j) (startAtGain g m i)) :
    ¬ Agree (0,0) site bottom (startRow (startAtGain g m i)) := by
  intro lo
  have z := (beforeContact w a lo).1.1
  have y := (Origin248.inletExposed j).1
  change bothUnit (inlet (factors j j) site bottom).1.r (inlet (factors j j) site bottom).1.x at z
  unfold bothUnit at z
  unfold Source241.unitPhase at y
  omega

end Seeker.Contact249
