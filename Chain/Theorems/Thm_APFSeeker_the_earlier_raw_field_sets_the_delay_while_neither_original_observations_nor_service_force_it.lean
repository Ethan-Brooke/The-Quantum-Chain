/-
APF Foundation Ledger — private research, Seeker 248
name: APFSeeker_the_earlier_raw_field_sets_the_delay_while_neither_original_observations_nor_service_force_it
title: The exact backward classification and the two independent limits on forcing the timing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Loader244 and Timing247.
statement: The exact backward classification and the two independent limits on forcing the timing. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_genuine_coupled_knock_delivers_either_of_the_two_preparations_on_the_old_keys
import Theorems.Thm_APFSeeker_one_and_the_same_earlier_room_allows_both_timing_choices_at_the_old_price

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

theorem finishAccount {C : NNReal} {hr : Respects C} {x : Room} {m : Memory}
    {i : Bool} {w : Word Fr gTwo gTwo} (t : trial C hr x w m i) :
    history C hr x (w.append served) (ready (launch (factors i i))) keys 3 :=
  t.2.2.2.2.2.2.2.2

/-- Fix one earlier raw room, the full original finish, the exact
resource set and every paid future. Both choices still occur. The paths
differ by two extra first-ring knocks before the same selection word. -/
theorem sameFinish (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x : Room} {m : Memory} {i : Bool} (w : Word Fr gTwo gTwo)
    (a : Executes step w x (entrance m i)) :
    let early := w.append onset
    let late := w.append delay
    let finishAt := ready (launch (factors i i))
    ∃ r s, trial C hr x early r i ∧ trial C hr x late s i ∧
      stable (entrance r i) ∧ stable (entrance s i) ∧
      tag (entrance r i) = true ∧ tag (entrance s i) = false ∧
      (matched r i ↔ earlierSign x.1.2 = true) ∧ (matched s i ↔ ¬ matched r i) ∧
      Executes step (early.append served) x finishAt ∧
      Executes step (late.append served) x finishAt ∧
      ∀ {g : Ctx} (v : Word Fr gTwo g),
        InClass C gTwo x ⟨g,(early.append served).append v⟩ ↔
        InClass C gTwo x ⟨g,(late.append served).append v⟩ := by
  intro early late finishAt
  obtain ⟨r,h,t,p,k⟩ := sameRoom C hc hr w a true
  obtain ⟨s,h',t',q,k'⟩ := sameRoom C hc hr w a false
  have first := finishAccount p
  have second := finishAccount q
  refine ⟨r,s,p,q,h,h',t,t',k.trans eq_comm,?_,first.1,second.1,?_⟩
  · rw [k',k]
    cases earlierSign x.1.2 <;> decide
  · intro g v
    exact (first.2.2.2.2.2 v).trans (second.2.2.2.2.2 v).symm

/-- In contrast, holding the policy fixed permits two indistinguishable
earlier starts. The same selected preparation delivers different required
times. Both routes serve. -/
theorem named248 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (policy : Tree (Word Fr gTwo gTwo) gTwo)
    {x : Room} {m : Memory} {i : Bool}
    (a : Executes step (FieldContinuation.answer policy x) x (entrance m i)) :
    let w := FieldContinuation.answer policy x
    trial C hr x w m i ∧ earlierSign x.1.2 = i ∧
    ∃ y, alike x y ∧ FieldContinuation.answer policy y = w ∧
      trial C hr y w m (!i) ∧ earlierSign y.1.2 = (!i) ∧
      (matched m (!i) ↔ ¬ matched m i) := by
  intro w
  obtain ⟨p,y,h,e,q,k⟩ := pairedTrial C hc hr (FieldContinuation.answer policy)
    (fun _ _ b => b.2.2.2 _ policy) a
  rw [← e] at q
  exact ⟨p,initialSign w a,y,h,e.symm,q,initialSign w q.1,k⟩

end Seeker.Origin248
