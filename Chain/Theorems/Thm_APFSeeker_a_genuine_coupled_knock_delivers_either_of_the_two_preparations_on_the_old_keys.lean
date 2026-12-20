/-
APF Foundation Ledger — private research, Seeker 248
name: APFSeeker_a_genuine_coupled_knock_delivers_either_of_the_two_preparations_on_the_old_keys
title: The ambiguity is realized even with an actual joint knock upstream of service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Loader244 and Timing247.
statement: The ambiguity is realized even with an actual joint knock upstream of service. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_chosen_word_serves_from_both_earlier_rooms_with_the_whole_original_bill
import Theorems.Thm_APFSeeker_one_fixed_earlier_field_allows_at_most_one_of_the_two_incoming_signs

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

/-- The earlier field has been turned back for this witness. No operation
constructing that starting field is being posited. -/
theorem actualPair (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    ∃ x y : Room, ∃ n : Memory, x.2 = m ∧ alike x y ∧ x.1.2 ≠ y.1.2 ∧
      trial C hr x coupled n i ∧ trial C hr y coupled n (!i) ∧
      (matched n (!i) ↔ ¬ matched n i) := by
  let F := inlet (factors i i)
  let x : Room := ((fun _ => false,turnField (turnField (turnField F))),m)
  let n := (act (.knockBoth (0,0)) x).2
  have e : Executes step coupled x (entrance n i) := by
    refine ⟨act (.knockBoth (0,0)) x,⟨trivial,rfl⟩,?_⟩
    have a : act (.knockBoth (0,0)) x = entrance n i :=
      Prod.ext (Prod.ext rfl (fieldCycle F)) rfl
    exact a
  obtain ⟨u,y,b,_,v,h⟩ := pairedTrial C hc hr (fun _ => coupled) (fun _ _ _ => rfl) e
  refine ⟨x,y,n,rfl,b,?_,u,v,h⟩
  intro same
  have ne := oneSign coupled coupled n n i (!i) rfl same e v.1
  cases i <;> contradiction

end Seeker.Origin248
