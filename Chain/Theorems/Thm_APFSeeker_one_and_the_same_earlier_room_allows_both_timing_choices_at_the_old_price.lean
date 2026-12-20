/-
APF Foundation Ledger — private research, Seeker 248
name: APFSeeker_one_and_the_same_earlier_room_allows_both_timing_choices_at_the_old_price
title: Both held signs can be prepared from the very same earlier room and only one matches
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Loader244 and Timing247.
statement: Both held signs can be prepared from the very same earlier room and only one matches. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_no_selection_from_the_earlier_continuations_enforces_the_required_sign
import Theorems.Thm_APFSeeker_the_relative_phase_of_the_two_entries_is_already_fixed_at_every_earlier_start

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

theorem heldTag (s : Room) (h : stable s) :
    tag s = ((view s).1.1 == (view s).2.1.1) := by
  obtain ⟨_,_,_,l,r⟩ := Return.pairRun Return.order s
  change ((readD (Return.L (Return.settled s))).1 ==
    (readD (Return.R (Return.settled s))).1) =
    ((readD (Return.L s)).1 == (readD (Return.R s)).1)
  have a : APFPaper5.K1.SideAndRing.held (Return.L s) := h 0
  have b : APFPaper5.K1.SideAndRing.held (Return.R s) := h 1
  unfold Return.settled
  rw [l,r,onHeld _ _ a,onHeld _ _ b]

/-- Settle, copy the first ring, and optionally advance only that ring
twice. Neither branch touches the earlier field or the book. -/
theorem bothSettings (s : Room) (b : Bool) :
    ∃ u, Executes step (if b then onset else delay) s u ∧
      stable u ∧ u.1 = s.1 ∧ tag u = b := by
  obtain ⟨e,_,g,h,c,_⟩ := enter s
  have eq : (view (captured s)).1 = (view (captured s)).2.1 :=
    congrArg readD ((c 0).trans (c 1).symm)
  cases b
  · obtain ⟨u,d,k,t,r,_⟩ := twoRun (captured s) h
    refine ⟨u,(executes_append step onset twiceHere _ _).mpr ⟨_,e,d⟩,k,t.trans g,?_⟩
    rw [heldTag u k,r]
    change (((rev (view (captured s)).1).1 == (view (captured s)).2.1.1) = false)
    rw [eq]
    exact (commonTurn _ false).2
  · refine ⟨_,e,h,g,?_⟩
    rw [heldTag _ h,eq]
    exact (commonTurn _ true).2

theorem sameRoom (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x : Room} {m : Memory} {i : Bool} (w : Word Fr gTwo gTwo)
    (a : Executes step w x (entrance m i)) (b : Bool) :
    ∃ n : Memory, stable (entrance n i) ∧ tag (entrance n i) = b ∧
      trial C hr x (w.append (if b then onset else delay)) n i ∧
      (matched n i ↔ b = earlierSign x.1.2) := by
  obtain ⟨u,e,h,g,t⟩ := bothSettings (entrance m i) b
  have iden : u = entrance u.2 i := Prod.ext g rfl
  have exec := (executes_append step w _ _ _).mpr ⟨_,a,e⟩
  rw [iden] at exec h t
  refine ⟨u.2,h,t,fullTrial C hc hr _ exec,?_⟩
  unfold matched
  rw [t,initialSign w a]
  have raw : relative (entrance u.2 i) = i := (rawCorner u.2 i).2.2
  rw [raw]

end Seeker.Origin248
