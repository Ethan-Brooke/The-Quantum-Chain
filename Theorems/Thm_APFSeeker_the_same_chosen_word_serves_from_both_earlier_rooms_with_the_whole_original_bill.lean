/-
APF Foundation Ledger — private research, Seeker 248
name: APFSeeker_the_same_chosen_word_serves_from_both_earlier_rooms_with_the_whole_original_bill
title: The entire preparation and original service preserve the full carried family at the three original addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Loader244 and Timing247.
statement: The entire preparation and original service preserve the full carried family at the three original addresses. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_earlier_starting_rooms_agree_in_every_admission_test_and_at_every_policy
import Theorems.Thm_APFSeeker_every_executed_prefix_reaching_the_empty_book_pays_only_the_existing_mark_keys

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

theorem fullTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x : Room} {m : Memory} {i : Bool} (w : Word Fr gTwo gTwo)
    (a : Executes step w x (entrance m i)) : trial C hr x w m i := by
  obtain ⟨own,pr,word,_,_,_,_,_,_,_,_,reach,_,h⟩ := named247 C hc hr m i
  obtain ⟨prun,t⟩ := prepend C hc hr _ _ a h
  exact ⟨a,(emptyBook w a).2.2,prun,own,pr,word,reach,
    t.2.2.2.2.1.mpr (Fork240.capacity C hc),t⟩

theorem pairedTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (choose : Room → Word Fr gTwo gTwo) (respects : ∀ x y, alike x y → choose x = choose y)
    {x : Room} {m : Memory} {i : Bool} (a : Executes step (choose x) x (entrance m i)) :
    trial C hr x (choose x) m i ∧
    ∃ y, alike x y ∧ choose x = choose y ∧ trial C hr y (choose y) m (!i) ∧
      (matched m (!i) ↔ ¬ matched m i) := by
  obtain ⟨y,b,c,d⟩ := bothStarts choose respects x m i a
  exact ⟨fullTrial C hc hr _ a,y,b,c,fullTrial C hc hr _ d,oneMatch m i⟩

end Seeker.Origin248
