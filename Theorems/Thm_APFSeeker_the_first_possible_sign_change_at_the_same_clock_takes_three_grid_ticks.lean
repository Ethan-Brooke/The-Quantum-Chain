/-
APF Foundation Ledger — private research, Seeker 255
name: APFSeeker_the_first_possible_sign_change_at_the_same_clock_takes_three_grid_ticks
title: At an empty book a sign change returning both axes to their original clocks needs at least three ticks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Reference252, Origins253 and Source254.
statement: At an empty book a sign change returning both axes to their original clocks needs at least three ticks. Original world supplied. Full home slice with remainder. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoArrivalTimesInOneUnprojectedSource

set_option autoImplicit false

namespace Seeker.Arrival255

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

open Seeker.Contact249
open Seeker.Origin248 (earlierSign turns counts)
open APFPaper6.TwoWaysGrid (JField)
open Seeker.Ancestry250
open APFOccupant.RingWordsSpread (RMove)
open APFSib.K2OnTallies (sMove sRun)
open APFOccupant APFSib.FormInSteps
open Seeker.Side251 (reading rawPair nativeRound)
open APFMark.Inside (modulator knockIn cellIn ringWireIn feedBack)
open APFMark.Wired (a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part)
open Seeker.Reference252 (saved localRing contactReadings named252)
open APFMark.Inside (knockFirstWire knockSecondWire)
open Seeker.Origins253
open APFOne.FieldContinuation (answer terminal)
open APFSib.Counting
open APFPaper6.TwoWaysGrid (zeroJ tickFirst tickSecond swapJ)
open Seeker.FieldLap130 (afterLap)
open Seeker.Source241 (written)
open Seeker.Raw243 (resetRun)
open Seeker.Match128 (six)
open Seeker.Run128 (sixRun)
open APFOne.TurnWriter (writer)

theorem beforeWrite {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (r : Executes step w x y) (b : ∀ j, y.1.1 j = false) :
    g.1.1 + g.1.2 + (counts w).2 • (1 : Fin 3) = h.1.1 + h.1.2 ∧
    ((counts w).2 = 0 → earlierSign y.1.2 = earlierSign x.1.2) := by
  induction w with
  | nil => cases r; exact ⟨by simp [counts],fun _ => rfl⟩
  | @cons g h k f w ih =>
    have clean : ∀ j, (Sum.inl j : Rec gTwo) ∉ keptFrag gTwo g h f := by
      intro j used
      have lit := (First224.bookLaw _ r j).mpr (Or.inr (Finset.mem_union_left _ used))
      rw [b] at lit
      contradiction
    obtain ⟨_,⟨_,rfl⟩,tail⟩ := r
    obtain ⟨c,d⟩ := ih tail b
    cases f with
    | marks => rw [counts]; exact ⟨c,d⟩
    | knockBoth => exact ⟨c,fun e => (d e).trans (Origin248.signStep _)⟩
    | @grid a a' m f =>
      have none (j : TiedGrid.Rc) (key : j ∈ TiedGrid.kf f) : False :=
        clean j (Finset.mem_map.mpr ⟨j,key,rfl⟩)
      cases f with
      | tick1 =>
        rw [counts]
        refine ⟨?_,fun e => (Nat.succ_ne_zero _ e).elim⟩
        simp only [add_smul,one_smul]
        rw [← c]
        dsimp only
        ac_rfl
      | tick2 =>
        rw [counts]
        refine ⟨?_,fun e => (Nat.succ_ne_zero _ e).elim⟩
        simp only [add_smul,one_smul]
        rw [← c]
        dsimp only
        ac_rfl
      | rd side p s | mk side p s =>
        exact (none (TiedGrid.wayRec side a p s) (Finset.mem_singleton_self _)).elim
      | rdPair p s | mkPair p s =>
        exact (none (TiedGrid.pairRec a p s) (Finset.mem_singleton_self _)).elim

theorem minimum {x y : Room} {w : W} (r : Executes step w x y)
    (b : ∀ j, y.1.1 j = false) (v : earlierSign y.1.2 ≠ earlierSign x.1.2) :
    3 ≤ (counts w).2 := by
  obtain ⟨c,d⟩ := beforeWrite w r b
  have nonzero := mt d v
  generalize (counts w).2 = n at *
  by_contra h
  have t : n = 1 ∨ n = 2 := by omega
  rcases t with rfl|rfl <;> exact (by decide : ¬ _) c

end Seeker.Arrival255
