/-
APF Foundation Ledger — private research, Seeker 251
name: APFSeeker_the_two_knocks_preserve_the_entire_first_modulator_and_reverse_the_second
title: The actual second-ring double turn fixes the first raw modulator and breaks any fixed internal reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200 and Ancestry250.
statement: The actual second-ring double turn fixes the first raw modulator and breaks any fixed internal reading. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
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
theorem literal (s : Room) : firstOf (after 1 s).2 = firstOf s.2 :=
  (APFMark.Wired.a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part s.2).2

theorem independent (s : Room) (h : stable s) :
    paidRun otherTwice s (delayed s) ∧ stable (delayed s) ∧
    firstOf (delayed s).2 = firstOf s.2 ∧
    reading (delayed s) 0 = reading s 0 ∧ reading (delayed s) 1 = rev (reading s 1) ∧
    rawPair (delayed s) = sRun [.knock 1,.knock 1] (rawPair s) ∧
    rawPair (delayed s) 0 = rawPair s 0 ∧ rawPair (delayed s) 1 = -rawPair s 1 ∧
    charge otherTwice = {inrE gTwo 1} := by
  obtain ⟨p,st,a,b,_⟩ := companion s h
  have v := (nativeRound s h 1).2.2.2
  have u := (nativeRound (after 1 s) (heldAfter 1 _ h) 1).2.2.2
  refine ⟨p,st,(literal (after 1 s)).trans (literal s),a,b,?_,congrArg output a,?_,?_⟩
  · exact u.trans (congrArg (sMove (.knock 1)) v)
  · exact (congrArg output b).trans
      ((show ∀ d : D, output (rev d) = -output d by decide +kernel) _)
  · rw [otherTwice,charge_append,Knock132.nativeCharge,Finset.union_idempotent]
    rfl

/-- Even the full first modulator together with the grid and book cannot
determine the second ring's ordered pair across these two reachable cuts. -/
theorem noInternal (s : Room) (h : stable s)
    (F : _ → _ → D) (a : F s.1 (firstOf s.2) = reading s 1) :
    F (delayed s).1 (firstOf (delayed s).2) ≠ reading (delayed s) 1 := by
  obtain ⟨p,_,u,_,b,_⟩ := independent s h
  rw [p.2.2,u,a,b]
  exact (show ∀ d : D, d ≠ rev d by decide +kernel) _

end Seeker.Side251
