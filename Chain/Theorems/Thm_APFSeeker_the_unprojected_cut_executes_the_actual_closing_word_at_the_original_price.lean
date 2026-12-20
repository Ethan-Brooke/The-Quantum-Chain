/-
APF Foundation Ledger — private research, Seeker 255
name: APFSeeker_the_unprojected_cut_executes_the_actual_closing_word_at_the_original_price
title: The exact receiving slice suffices for the complete service with the full spent union
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Reference252, Origins253 and Source254.
statement: The exact receiving slice suffices for the complete service with the full spent union. Original world supplied. Full home slice with remainder. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_active_marks_and_both_comparisons_see_only_the_receiving_slice
import Theorems.Thm_APFSeeker_the_first_writer_removes_the_remainder_and_recovers_the_same_literal_room

set_option autoImplicit false

namespace Seeker.Arrival255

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
open APFPaper6.TwoWaysGrid (zeroJ tickFirst tickSecond swapJ)
open Seeker.FieldLap130 (afterLap)
open Seeker.Source241 (written)
open Seeker.Raw243 (resetRun)
open Seeker.Match128 (six)
open Seeker.Run128 (sixRun)
open APFOne.TurnWriter (writer)

theorem focusCost : charge focusWord ⊆ keys := by
  unfold focusWord
  rw [charge_append,FieldLap130.cost,Finset.union_empty]
  exact (resetRun (cutAt Pair083.named83 true)).2

theorem extend (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x s a b : Room} {w : W} (run : Executes step w x s) (c : charge w = ∅)
    (e : Executes step focusWord (endRow s) a) (k : reaches C hr a)
    (eq : ready a = ready b) :
    InClass C gTwo x ⟨gTwo,w.append service⟩ ∧
    history C hr x (w.append service) (ready b) keys 3 := by
  have q := Contact249.path s
  let u := w.append (Contact249.route.append focusWord)
  have r : Executes step u x a := (executes_append step _ _ _ _).mpr
    ⟨s,run,(executes_append step _ _ _ _).mpr ⟨_,q.1,e⟩⟩
  have z : charge u ⊆ keys := by
    unfold u
    rw [charge_append,c,Finset.empty_union,charge_append]
    exact Finset.union_subset q.2.1 focusCost
  have p : w.append service = u.append Coupling.trial := by
    simp only [u,service,focusWord,Past245.closeWord,Word.append_assoc]
  rw [p,← eq]
  exact Loader244.full C hc hr _ _ _ r z k

theorem complete (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x s t : Room} {w : W} {p : Joint2} (run : Executes step w x s)
    (c : charge w = ∅) (h : agreesHere s t) (ref : Contact249.full C hr t p) :
    delivered C hr x w s t := by
  obtain ⟨own,pr,word,_,_,_,_,_,_,_,_,f,k,_⟩ := ref
  obtain ⟨a,e,d⟩ := focusFrom (comparison h).2.1 f
  obtain ⟨g,i,j⟩ := recovery C hc hr d k
  exact ⟨run,c,h,own,pr,word,(east s).1,(east s).2.1,(middle s).1,(middle s).2.1,
    (samples s).1,(samples s).2.1,(west s).1,(west s).2.1,
    a,launch p,e,f,d,g,i,j,extend C hc hr run c e g j⟩

end Seeker.Arrival255
