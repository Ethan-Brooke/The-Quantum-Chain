/-
APF Foundation Ledger — private research, Seeker 248
name: APFSeeker_a_blank_book_and_an_earlier_common_phase_are_exactly_necessary_and_sufficient
title: Every preimage under common turns is realized by actual coupled knocks followed by the original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Loader244 and Timing247.
statement: Every preimage under common turns is realized by actual coupled knocks followed by the original service. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_chosen_word_serves_from_both_earlier_rooms_with_the_whole_original_bill
import Theorems.Thm_APFSeeker_any_history_into_the_exact_blank_packet_keeps_its_field_up_to_a_common_turn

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

theorem turnRun (n : ℕ) (x : Room) :
    ∃ y, Executes step (turns n) x y ∧ y.1.1 = x.1.1 ∧
      y.1.2 = (turnField^[n]) x.1.2 := by
  induction n generalizing x with
  | zero => exact ⟨x,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨y,r,b,e⟩ := ih (act (.knockBoth (0,0)) x)
    exact ⟨y,⟨_,⟨trivial,rfl⟩,r⟩,b,e⟩

theorem recover (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (x : Room) (i : Bool)
    (b : ∀ r, x.1.1 r = false) (n : ℕ)
    (h : (turnField^[n]) x.1.2 = inlet (factors i i)) :
    ∃ m, trial C hr x (turns n) m i := by
  obtain ⟨y,a,q,g⟩ := turnRun n x
  have e : y = entrance y.2 i :=
    Prod.ext (Prod.ext (q.trans (funext b)) (g.trans h)) rfl
  refine ⟨y.2,fullTrial C hc hr _ ?_⟩
  rw [e] at a
  exact a

/-- An exact classification. Memory at the entrance may be the one
actually reached. No specified alignment of that memory is assumed. -/
theorem preparationIff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (x : Room) (i : Bool) :
    (∃ w m, trial C hr x w m i) ↔
    (∀ r, x.1.1 r = false) ∧ ∃ n : ℕ, (turnField^[n]) x.1.2 = inlet (factors i i) := by
  constructor
  · rintro ⟨w,m,a⟩
    obtain ⟨b,_,p⟩ := fromStart w a.1
    exact ⟨b,_,p⟩
  · rintro ⟨b,n,h⟩
    exact ⟨turns n,recover C hc hr x i b n h⟩

end Seeker.Origin248
