/-
APF Foundation Ledger — private research, Seeker 251
name: APFSeeker_every_shared_and_single_knock_history_reads_as_the_existing_strip_run
title: Execution of any listed knock history induces the original K2 strip action
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200 and Ancestry250.
statement: Execution of any listed knock history induces the original K2 strip action. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_knock_of_the_original_wire_is_one_round_of_the_two_sides

set_option autoImplicit false

namespace Seeker.Side251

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
theorem composed {n : ℕ} (u v : List (RMove n)) (x : Fin n → ℤ × ℤ) :
    sRun (u ++ v) x = sRun u (sRun v x) := by
  induction u with
  | nil => rfl
  | cons m u ih => rw [List.cons_append,sRun,ih,sRun]

theorem allKnocks (xs : List Move) {s t : Room} (h : stable s)
    (e : Executes step (word xs) s t) :
    stable t ∧ rawPair t = sRun (stripWord xs) (rawPair s) := by
  induction xs generalizing s with
  | nil =>
    have eq : s = t := e
    subst t
    exact ⟨h,rfl⟩
  | cons m xs ih =>
    cases m with
    | none =>
      obtain ⟨v,u,q⟩ := (executes_append step coupled (word xs) s t).mp e
      have same : v = nextBoth s := by
        rcases u with ⟨_,⟨_,rfl⟩,rfl⟩
        rfl
      subst v
      obtain ⟨_,h',k⟩ := bothRound s h
      obtain ⟨p,f⟩ := ih h' q
      exact ⟨p,by rw [f,k,stripWord,composed]⟩
    | some k =>
      obtain ⟨v,u,q⟩ := (executes_append step (nativeWord k) (word xs) s t).mp e
      have same : v = after k s := by
        rcases u with ⟨_,⟨_,rfl⟩,rfl⟩
        obtain ⟨_,⟨_,rfl⟩,eq⟩ := nativeRuns k s
        exact eq
      subst v
      obtain ⟨_,h',_,c⟩ := nativeRound s h k
      obtain ⟨p,f⟩ := ih h' q
      exact ⟨p,by rw [f,c,stripWord,composed]; rfl⟩

end Seeker.Side251
