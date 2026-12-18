/-
APF Foundation Ledger — private research, Seeker 260
name: APFSeeker_the_driven_contacts_decode_the_second_sign_of_one_ring_and_the_first_of_the_other
title: The driven contacts retain a cross comparison through the eight updates
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, Source241, Arrival255, Start256, Gate258, Write259 and Drive197.
statement: The driven contacts retain a cross comparison through the eight updates. Original supplied world. Comparison through the original writer, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_fixed_feedback_paths_leave_the_prewrite_grid_and_book_intact
import Theorems.Thm_APFSeeker_the_earlier_response_switches_openings_but_the_later_response_does_not
import Theorems.Thm_APFSeeker_the_two_physical_inputs_hold_the_loaded_answer_after_the_eight_updates
import Definitions.Def_APFSeeker_ClockAfterFeedback260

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

open Seeker.Drive197 (contact)
open Seeker.Cells151 (bit)

theorem drivenPair (d e : D) :
    let m := canonical97 d e
    let t := probe false (src m)
    drives (loaded (bank t)) = answers d e ∧ drives (settledResponse m) = answers d e := by
  intro m t
  obtain ⟨a,b,_⟩ := fromMarks d e true
  have hd : headRead (src m) = J d := a
  have sv : tag (src m) = (d.1 == e.1) := b
  obtain ⟨_,h,out⟩ := halfRow (src m)
  obtain ⟨eq,val⟩ := driven _ h
  have r : drives (endRoom t) = answers d e := by
    rw [out,(early (src m)).1,hd,sv] at val
    refine val.trans ?_
    exact (show ∀ x y : D,
      let p := J (aim (J x) (x.1 == y.1))
      let q := J x
      (toggle (p.1 == p.2) (x.1 == y.1),toggle (!(q.1 == q.2)) (!(x.1 == y.1))) =
      answers x y by decide +kernel) d e
  exact ⟨eq.trans r,r⟩

theorem probeContact (j : Fin 2) (s : Room) : bit s (contact j) = port j (drives s) := by
  fin_cases j <;> rfl

theorem positive (d e : D) (j : Fin 2) (x : Room) :
    Executes step (contactRead j) (settledResponse (canonical97 d e)) x ↔
    port j (answers d e) = true ∧ x = settledResponse (canonical97 d e) := by
  rw [contactRead,Cells151.readIff,probeContact]
  exact and_congr (congrArg (fun b => port j b = true) (drivenPair d e).2).to_iff Iff.rfl

theorem exchanged (d e : D) (j : Fin 2) :
    let t := settledResponse (canonical97 d e)
    let u := settledResponse (canonical97 d (rev e))
    (Executes step (contactRead j) t t ↔ ¬ Executes step (contactRead j) u u) ∧
    t.1 = u.1 ∧ t.2 ≠ u.2 := by
  intro t u
  have neq : answers d e ≠ answers d (rev e) :=
    (show ∀ x y : D, answers x y ≠ answers x (rev y) by decide) d e
  refine ⟨?_,?_,?_⟩
  · unfold t u
    rw [positive,positive,and_iff_left rfl,and_iff_left rfl]
    exact (show ∀ x y : D, ∀ k : Fin 2,
      port k (answers x y) = true ↔ ¬ port k (answers x (rev y)) = true by decide) d e j
  · exact WordGrid138.sameGrid initialResponse
      (Gate258.inputGrid _ _ (oneHeading d e (rev e)))
      (feedbackRun (src (canonical97 d e)) false true).1
      (feedbackRun (src (canonical97 d (rev e))) false true).1
  · intro eq
    have a : drives t = drives u :=
      congrArg (fun m : Memory => ((context89 m 0).1,(context89 m 1).1)) eq
    exact neq ((drivenPair d e).2.symm.trans (a.trans (drivenPair d (rev e)).2))

end Seeker.Feed260
