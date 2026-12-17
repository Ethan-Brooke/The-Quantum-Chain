/-
APF Foundation Ledger — private research, Seeker 248
name: APFSeeker_the_original_writer_and_complete_task_are_preserved_on_the_partner_history
title: The alternating conjugation transports admitted histories with the full price and the original writer class
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Loader244 and Timing247.
statement: The alternating conjugation transports admitted histories with the full price and the original writer class. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_chosen_word_serves_from_both_earlier_rooms_with_the_whole_original_bill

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

open APFOne.FieldContinuation (terminal)
open Seeker.Source242 (invariant)
open Seeker.Source241 (written)

theorem endOf {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (a : Executes step w x y) : terminal w x = y := by
  induction w with
  | nil => exact a
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,run⟩ := a
    exact ih run

theorem forward (d : ℤ) {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (a : Executes step w x y) :
    ∃ e, Executes step w (partner d x) (partner e y) := by
  obtain ⟨e,z⟩ := nextPair d w x
  obtain ⟨p,r⟩ := (everyWord d w x).mpr ⟨_,a⟩
  rw [endOf w a,endOf w r] at z
  rw [z] at r
  exact ⟨e,r⟩

theorem sameLedger (d e : ℤ) {C : NNReal} {hr : Respects C} {n : NNReal}
    {x y : Room} {w : Word Fr gTwo gTwo} {spent : Finset (Rec gTwo)}
    (h : history C hr x w y spent n) (a : Executes step w (partner d x) (partner e y)) :
    history C hr (partner d x) w (partner e y) spent n := by
  have same := (allAnswers d x).2.2.1 C
  refine ⟨a,?_,h.2.2.1,h.2.2.2.1,?_,?_⟩
  · intro t ht
    rw [invariant]
    exact h.2.1 t ht
  · rw [← same]
    exact h.2.2.2.2.1
  · intro g v
    rw [← same,everyWord]
    exact h.2.2.2.2.2 v

theorem sameWriter (d : ℤ) {C : NNReal} {hr : Respects C} {x : Room}
    (p : reaches C hr x) :
    reaches C hr (partner d x) ∧ ∃ e, ready (partner d x) = partner e (ready x) := by
  obtain ⟨a,h,c,b⟩ := p
  obtain ⟨e,r⟩ := forward d Coupling.trial h.1
  have eq : ready (partner d x) = partner e (ready x) := endOf _ r
  obtain ⟨k,q⟩ := nextPair d Coupling.motion x
  have f : Match128.six (partner d x) = partner k (Match128.six x) := q
  obtain ⟨guard,j,u⟩ := fragment k (TurnWriter.writer site) (Match128.six x)
  have g : written (partner d x) = partner j (written x) := by
    unfold written
    rw [f]
    exact u
  refine ⟨⟨?_,?_,⟨?_,rfl⟩,?_⟩,e,eq⟩
  · rw [← (allAnswers d x).2.2.1 C]
    exact a
  · rw [eq]
    exact sameLedger d e h r
  · rw [f]
    exact guard.mpr c.1
  · rw [g,invariant]
    exact b

end Seeker.Origin248
