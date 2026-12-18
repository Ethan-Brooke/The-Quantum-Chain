/-
APF Foundation Ledger — private research, Seeker 254
name: APFSeeker_one_common_earlier_room_per_mark_reading_is_the_exact_missing_condition
title: A common physical predecessor for each mark reading is necessary and sufficient on held sources
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Side251 Reference252, Origins253 and Sib Counting.
statement: A common physical predecessor for each mark reading is necessary and sufficient on held sources. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_incoming_sign_labels_exactly_two_orbits_of_the_shared_turn
import Theorems.Thm_APFSeeker_adaptive_selection_of_a_preparation_is_no_stronger_than_one_wire

set_option autoImplicit false

namespace Seeker.Source254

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

theorem priorPossible {x : Room} {i : Bool} (p : x = cutAt x.2 i) : possible x :=
  origin (x := x) (w := .nil gTwo) (m := x.2) (i := i) p

theorem sourceOrbit (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x y : Room} {i j : Bool} (a : x = cutAt x.2 i) (b : y = cutAt y.2 j) :
    fromOne C hr x y ↔ sameOrbit x y :=
  (commonSource C hc hr a b).trans (fieldOrbit (priorPossible a) (priorPossible b)).symm

theorem directed (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x y : Room} {i j : Bool} (a : x = cutAt x.2 i) (b : y = cutAt y.2 j) :
    fromOne C hr x y ↔ ∃ k : ℕ, k < 4 ∧ leg C hr x (prepare k y.2) y.2 j := by
  constructor
  · intro f
    have d := (commonSource C hc hr a b).mp f
    have e := (priorSign a).symm.trans (d.trans (priorSign b))
    subst j
    have z := sameSign C hc hr x.2 y.2 i
    exact Eq.mp (congrArg (fun s => ∃ k : ℕ, k < 4 ∧ leg C hr s (prepare k y.2) y.2 i) a.symm) z
  · rintro ⟨k,_,p⟩
    exact ⟨x,i,j,a,b,⟨.nil _,priced C hc hr a⟩,_,p⟩

theorem named254 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (P : Room → Prop) (h : installed P) :
    ((∀ x y, P x → P y → bits x.2 = bits y.2 → fromOne C hr x y) ↔ signDetermined P) ∧
    ((∃ t, selects C hr P t) ↔ signDetermined P) ∧
    ((∃ e, preservesFirst (arrange e) ∧ fitsAll C hr P (useWire (arrange e))) ↔
      signDetermined P) := by
  have a := named253 C hc hr P h
  refine ⟨?_,?_,a⟩
  · have k (x y) (hx : P x) (hy : P y) :
        fromOne C hr x y ↔ earlierSign x.1.2 = earlierSign y.1.2 := by
      obtain ⟨_,_,p⟩ := h x hx
      obtain ⟨_,_,q⟩ := h y hy
      exact commonSource C hc hr p q
    exact ⟨fun r x y hx hy u => (k x y hx hy).mp (r x y hx hy u),
      fun r x y hx hy u => (k x y hx hy).mpr (r x y hx hy u)⟩
  · rw [adaptive C hc hr P]
    refine ⟨fun ⟨_,f⟩ => markNecessity f,fun e => ?_⟩
    obtain ⟨u,_,f⟩ := a.mpr e
    exact ⟨_,f⟩

end Seeker.Source254
