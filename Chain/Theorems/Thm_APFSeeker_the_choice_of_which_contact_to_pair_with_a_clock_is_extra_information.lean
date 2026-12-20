/-
APF Foundation Ledger — private research, Seeker 260
name: APFSeeker_the_choice_of_which_contact_to_pair_with_a_clock_is_extra_information
title: The two opposite timing assignments and the information they require
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, Source241, Arrival255, Start256, Gate258, Write259 and Drive197.
statement: The two opposite timing assignments and the information they require. Original supplied world. Comparison through the original writer, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_exactly_one_input_contact_can_be_read_and_it_permits_both_timings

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

theorem assignments (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (d e : D) (i : Bool) :
    let m := canonical97 d e
    let j : Fin 2 := if (d.1 == d.2) = i then 1 else 0
    let k : Fin 2 := if (d.1 == d.2) = i then 0 else 1
    (InClass C gTwo (src m) ⟨gTwo,dispatch (contactRead j) i⟩ ↔ high (atTime i (src m))) ∧
    (InClass C gTwo (src m) ⟨gTwo,dispatch (contactRead k) i⟩ ↔ ¬ high (atTime i (src m))) := by
  intro m j k
  have a : high (atTime i (src m)) ↔ (d.1 == e.1) = i :=
    (bothCuts C hc hr m i).2.2.trans (congrArg (fun b => b = i) (onMarks d e)).to_iff
  have f : ∀ x y : D, ∀ b : Bool,
      (port (if (x.1 == x.2) = b then 1 else 0) (answers x y) = true ↔ (x.1 == y.1) = b) ∧
      (port (if (x.1 == x.2) = b then 0 else 1) (answers x y) = true ↔ ¬ (x.1 == y.1) = b) :=
    by decide +kernel
  exact ⟨(exactGuard C hc hr d e j i).trans ((f d e i).1.trans a.symm),
    (exactGuard C hc hr d e k i).trans ((f d e i).2.trans (not_congr a.symm))⟩

theorem noDriveClock :
    ¬ ∃ f : Bool × Bool → Bool, ∀ d e : D,
      f (drives (settledResponse (canonical97 d e))) = savedBit (canonical97 d e) := by
  rintro ⟨f,h⟩
  have l := h (false,false) (false,false)
  have r := h (true,false) (false,false)
  rw [(drivenPair _ _).2,onMarks] at l r
  have lt : f (false,true) = true := l
  have rt : f (false,true) = false := r
  exact Bool.false_ne_true (rt.symm.trans lt)

theorem twoOutcomes (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (d e : D) :
    let m := canonical97 d e
    ∃ j : Fin 2,
      (∀ i : Bool, InClass C gTwo (src m) ⟨gTwo,dispatch (contactRead j) i⟩ ∧
        history C hr (src m) (dispatch (contactRead j) i) (ready (focused m i)) keys 3) ∧
      (high (src m) ↔ ¬ high (Arrival255.later (src m))) ∧
      Write259.record m false = CornerScalar.state (-1,0) (Write259.record m true) ∧
      (Write259.record m false).1.1 = (Write259.record m true).1.1 ∧
      (Write259.record m false).2 = (Write259.record m true).2 := by
  intro m
  obtain ⟨j,r,_⟩ := oneContact C hc hr d e
  exact ⟨j,r,(matchTimes C hc hr m).2.2,Write259.opposite C hc hr m⟩

end Seeker.Feed260
