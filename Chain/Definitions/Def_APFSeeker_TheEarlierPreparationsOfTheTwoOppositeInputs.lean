/-
APF Foundation Ledger — private research, Seeker 248
name: APFSeeker_TheEarlierPreparationsOfTheTwoOppositeInputs
title: The two actual entrances and the prewrite agreement tested on each history
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Loader244 and Timing247.
statement: The two actual entrances and the prewrite agreement tested on each history. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_incoming_cell_picks_out_a_unique_residue_but_original_service_allows_every_delay
import Theorems.Thm_APFSeeker_the_whole_service_allows_each_held_sign_and_only_one_matches_the_inlet
import Theorems.Thm_APFSeeker_the_four_actual_arrays_test_the_timed_table_before_the_same_writer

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

/-- The literal old packets include the blank book and the entire mark memory. -/
def entrance (m : Memory) (i : Bool) : Room := source m (factors i i)

/-- This criterion is read before the reset or the writer. -/
def matched (m : Memory) (i : Bool) : Prop :=
  tag (entrance m i) = relative (entrance m i)

/-- Give the selection rule all old admissions at all budgets, every listed
decision tree and the actual book and memory of the earlier input. -/
def alike {g : Ctx} (x y : St g) : Prop :=
  x.1.1 = y.1.1 ∧ x.2 = y.2 ∧
  (∀ C, InClass C g x = InClass C g y) ∧
  ∀ (A : Type) (t : Tree A g), FieldContinuation.answer t x = FieldContinuation.answer t y

/-- The actual native preparation is appended to the front of the old
word. Both the matched and the mismatched test reach the old service. -/
def trial (C : NNReal) (hr : Respects C) (x : Room) (w : Word Fr gTwo gTwo)
    (m : Memory) (i : Bool) : Prop :=
  Executes step w x (entrance m i) ∧ charge w ⊆ keys ∧
  InClass C gTwo x ⟨gTwo,w⟩ ∧
  (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
  sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
  sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
  reaches C hr (launch (factors i i)) ∧
  InClass C gTwo x ⟨gTwo,w.append served⟩ ∧
  history C hr x (w.append served) (ready (launch (factors i i))) keys 3

end Seeker.Origin248
