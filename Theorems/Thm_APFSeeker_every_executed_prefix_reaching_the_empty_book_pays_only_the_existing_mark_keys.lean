/-
APF Foundation Ledger — private research, Seeker 248
name: APFSeeker_every_executed_prefix_reaching_the_empty_book_pays_only_the_existing_mark_keys
title: The empty book at the entrance bounds the cost of every earlier preparation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Loader244 and Timing247.
statement: The empty book at the entrance bounds the cost of every earlier preparation. Original world supplied. Sign calibration tested separately.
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

/-- No grid key can appear and no successful read can have been
hidden by a subsequent reset of the grid book. -/
theorem emptyBook {g : Ctx} {x : St g} {m : Memory} {i : Bool}
    (w : Word Fr g gTwo) (e : Executes step w x (entrance m i)) :
    (∀ r, x.1.1 r = false) ∧ (∀ r, Sum.inl r ∉ charge w) ∧ charge w ⊆ keys := by
  have h (r : TiedGrid.Rc) : ¬ (x.1.1 r = true ∨ Sum.inl r ∈ charge w) :=
    fun a => Bool.false_ne_true ((First224.bookLaw w e r).mpr a)
  refine ⟨fun r => Bool.eq_false_iff.mpr (fun a => h r (.inl a)),
    fun r a => h r (.inr a),?_⟩
  intro r used
  cases r with
  | inl k => exact False.elim (h k (.inr used))
  | inr j =>
    rw [keys,ServingMotion.original_records]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)

theorem prepend (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x y : Room} {m : Memory} {i : Bool} (w v : Word Fr gTwo gTwo)
    (e : Executes step w x (entrance m i)) (t : history C hr (entrance m i) v y keys 3) :
    InClass C gTwo x ⟨gTwo,w⟩ ∧ history C hr x (w.append v) y keys 3 := by
  have lim := (emptyBook w e).2.2
  have ex := (executes_append step w v x y).mpr ⟨_,e,t.1⟩
  have cost : charge (w.append v) = keys := by
    rw [charge_append,t.2.2.1,Finset.union_eq_right.mpr lim]
  refine ⟨⟨⟨_,e⟩,?_⟩,ex,t.2.1,cost,Relative225.price C _ _ _ ex _ cost _ Fork240.basic⟩
  change calibration gTwo (charge w) ≤ cap C gTwo
  have k := Fork240.capacity C hc
  rw [← Fork240.basic] at k
  exact le_trans (show calibration gTwo (charge w) ≤ calibration gTwo keys from
    Nat.cast_le.mpr (Finset.card_le_card lim)) k

end Seeker.Origin248
