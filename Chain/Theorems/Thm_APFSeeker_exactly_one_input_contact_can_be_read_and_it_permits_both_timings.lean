/-
APF Foundation Ledger — private research, Seeker 260
name: APFSeeker_exactly_one_input_contact_can_be_read_and_it_permits_both_timings
title: Exact full-history admission for both clocks after the same physical contact
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, Source241, Arrival255, Start256, Gate258, Write259 and Drive197.
statement: Exact full-history admission for both clocks after the same physical contact. Original supplied world. Comparison through the original writer, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_driven_contacts_decode_the_second_sign_of_one_ring_and_the_first_of_the_other
import Theorems.Thm_APFSeeker_the_receiver_can_still_start_now_or_wait_after_the_very_same_response

set_option autoImplicit false

namespace Seeker.Feed260

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Read246
open Seeker.Timing247 (onset captured observe tag enter)
open Seeker.Contact249
open Seeker.Origin248 (entrance earlierSign)
open Seeker.Ancestry250 (cutAt high)
open Seeker.Arrival255
open Seeker.Start256
open Seeker.Gate258 (lead arrive agrees)
open Seeker.Source241 (initial written)
open Seeker.Raw243 (reset resetRun)
open Seeker.Pair083 (named83)
open Seeker.Ancestry250 (gainFor)
open Seeker.Derivation (flatWrite)
open APFPaper6.TwoWays (Joint2)
open Seeker.RingTest (J)
open Seeker.Write259 (cleared focused)
open Seeker.Relay196 (bank present)
open Seeker.Drive197 (endRoom)
open Seeker.Knock132 (after)
open Seeker.Timing247 (aim)
open Seeker.Raw243 (native headings)
open Seeker.Domain089 (context89)
open Seeker.Frame194 (paired reading)
open Seeker.RingTest (readD)
open Seeker.Relay196 (members reopened)
open Seeker.Drive197 (lit loaded toggle)
open APFPaper6.TurnRule3 (Num4)
open APFPaper6.MarkWorld (relay)
open APFSib.Undoing (famSum)
open APFMark.Inside (signZ drawCell)
open LawsOfForm (value)

theorem readNeeded (m : Memory) (j : Fin 2) (i : Bool) (z : Room)
    (h : Executes step (dispatch (contactRead j) i) (src m) z) :
    ∃ t, Executes step (contactRead j) (settledResponse m) t := by
  rw [dispatch,executes_append] at h
  obtain ⟨_,a,_⟩ := h
  rw [executes_append] at a
  obtain ⟨_,b,_⟩ := a
  rw [executes_append] at b
  obtain ⟨_,c,_⟩ := b
  rw [executes_append] at c
  obtain ⟨t,u,_⟩ := c
  exact ⟨t,(splitAfter (sendRun m).1 _ _).mp u⟩

theorem checkedRun (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (d e : D)
    (j : Fin 2) (a : port j (answers d e) = true) (i : Bool) :
    let m := canonical97 d e
    let w := dispatch (contactRead j) i
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ reaches C hr (focused m i) ∧
    InClass C gTwo (src m) ⟨gTwo,w⟩ ∧
    history C hr (src m) w (ready (focused m i)) keys 3 :=
  named C hc hr _ (contactRead j) ((positive d e j _).mpr ⟨a,rfl⟩)
    (Cells151.cost (Drive197.contact j)) i

theorem exactGuard (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (d e : D) (j : Fin 2) (i : Bool) :
    InClass C gTwo (src (canonical97 d e)) ⟨gTwo,dispatch (contactRead j) i⟩ ↔
      port j (answers d e) = true := by
  constructor
  · intro h
    obtain ⟨z,go⟩ := h.1
    obtain ⟨t,u⟩ := readNeeded _ j i z go
    exact ((positive d e j t).mp u).1
  · intro a
    exact (checkedRun C hc hr d e j a i).2.2.2.2.1

theorem oneContact (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (d e : D) :
    ∃! j : Fin 2, ∀ i : Bool,
      InClass C gTwo (src (canonical97 d e)) ⟨gTwo,dispatch (contactRead j) i⟩ ∧
      history C hr (src (canonical97 d e)) (dispatch (contactRead j) i)
        (ready (focused (canonical97 d e) i)) keys 3 := by
  have uniq : ∃! j : Fin 2, port j (answers d e) = true := by
    unfold answers
    cases (d.2 == e.1)
    · refine ⟨0,rfl,?_⟩
      intro j hj
      fin_cases j
      · rfl
      · exact False.elim (Bool.false_ne_true hj)
    · refine ⟨1,rfl,?_⟩
      intro j hj
      fin_cases j
      · exact False.elim (Bool.false_ne_true hj)
      · rfl
  obtain ⟨j,h,f⟩ := uniq
  exact ⟨j,fun i => (checkedRun C hc hr d e j h i).2.2.2.2,
    fun k a => f k ((exactGuard C hc hr d e k true).mp (a true).1)⟩

end Seeker.Feed260
