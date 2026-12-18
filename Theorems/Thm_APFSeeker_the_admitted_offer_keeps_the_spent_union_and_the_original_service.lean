/-
APF Foundation Ledger — private research, Seeker 258
name: APFSeeker_the_admitted_offer_keeps_the_spent_union_and_the_original_service
title: The full prefix bill at the two cuts and the original service after either cut
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 2 gauge supplement v2.14, APFOne, Arrival255, Start256, Frame257.
statement: The full prefix bill at the two cuts and the original service after either cut. Original supplied world. Comparison before service, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_captured_cell_compares_the_incoming_sign_in_every_local_frame

set_option autoImplicit false

namespace Seeker.Gate258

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

theorem admission {g : Ctx} (C : NNReal) (m : Memory) (i : Bool) (v : Word Fr gTwo g) :
    offered C m i v ↔ (∃ t, Executes step v (arrive m i) t) ∧
      calibration gTwo (charge onset ∪ charge v) ≤ cap C gTwo := by
  change ((∃ t, Executes step ((lead m i).append v) (src m) t) ∧
    calibration gTwo (charge ((lead m i).append v)) ≤ cap C gTwo) ↔ _
  simp only [splitAfter (leadRun m i).1,charge_append,(leadRun m i).2]

theorem serviceAt (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    Executes step (lead m i) (src m) (arrive m i) ∧
    blank (arrive m i) ∧ offered C m i resume ∧
    receipt C hr m i ((lead m i).append resume) ∧
    (agrees (arrive m i) ↔ high (atTime i (src m))) := by
  have word : (lead m i).append resume = trial (savedBit m) i := by
    simp only [lead,trial,Word.append_assoc]
  have r := (runIf C hc hr m (savedBit m) i).mpr rfl
  have a := (admitIff C hc hr m (savedBit m) i).mpr rfl
  refine ⟨(leadRun m i).1,(incoming m i).1,?_,word.symm ▸ r,?_⟩
  · rw [offered,word]
    exact a
  · exact (matchIff m i).trans (bothCuts C hc hr m i).2.2.symm

theorem changes (m : Memory) :
    Executes step delay (arrive m true) (arrive m false) ∧
    charge delay = ∅ ∧
    (agrees (arrive m true) ↔ ¬ agrees (arrive m false)) := by
  refine ⟨FieldLap130.run true (captured (src m)),FieldLap130.cost true,?_⟩
  rw [matchIff,matchIff]
  cases savedBit m <;> decide

end Seeker.Gate258
