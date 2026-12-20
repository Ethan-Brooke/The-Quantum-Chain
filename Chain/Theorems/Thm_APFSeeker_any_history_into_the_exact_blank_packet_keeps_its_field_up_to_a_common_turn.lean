/-
APF Foundation Ledger — private research, Seeker 248
name: APFSeeker_any_history_into_the_exact_blank_packet_keeps_its_field_up_to_a_common_turn
title: All preparations reaching the literal packet contain no grid fragment and only turn the old field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Loader244 and Timing247.
statement: All preparations reaching the literal packet contain no grid fragment and only turn the old field. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_executed_prefix_reaching_the_empty_book_pays_only_the_existing_mark_keys
import Theorems.Thm_APFSeeker_no_grid_tick_can_end_at_the_lower_corner_of_the_primitive_packet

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

/-- Work from the final state back through every cut. The book
excludes both kinds of acquisition and both kinds of read. The exposed
corner excludes either tick. The remaining steps preserve that corner. -/
theorem trace {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (run : Executes step w x y) (blank : ∀ r, y.1.1 r = false) (cornerAt : exposed y.1.2) :
    exposed x.1.2 ∧ (counts w).2 = 0 ∧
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
    | knockBoth => exact ⟨previousTurn _ atCut,steps,turn⟩
    | @grid c c' m f =>
      have none (r : TiedGrid.Rc) (key : r ∈ TiedGrid.kf f) : False :=
        clean r (Finset.mem_map.mpr ⟨r,key,rfl⟩)
      cases f with
      | tick1 => exact ((lastTick (c.1+1) x.1.2).1 atCut).elim
      | tick2 => exact ((lastTick (c.2+1) x.1.2).2 atCut).elim
      | rd b p s | mk b p s =>
        exact (none (TiedGrid.wayRec b c p s) (Finset.mem_singleton_self _)).elim
      | rdPair p s | mkPair p s =>
        exact (none (TiedGrid.pairRec c p s) (Finset.mem_singleton_self _)).elim

theorem fromStart {g : Ctx} {x : St g} {i : Bool} {m : Memory} (w : Word Fr g gTwo)
    (a : Executes step w x (entrance m i)) :
    (∀ r, x.1.1 r = false) ∧ (counts w).2 = 0 ∧
      (turnField^[(counts w).1]) x.1.2 = inlet (factors i i) :=
  ⟨(emptyBook w a).1,(trace w a (fun _ => rfl) (inletExposed i)).2⟩

end Seeker.Origin248
