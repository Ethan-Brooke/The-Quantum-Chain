/-
APF Foundation Ledger — private research, Seeker 247
name: APFSeeker_the_captured_sign_selects_a_held_pair_on_one_common_prefix
title: A fixed executed prefix selects the early or late reading on exactly the two existing mark addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Past245 and Read246.
statement: A fixed executed prefix selects the early or late reading on exactly the two existing mark addresses. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_existing_wire_selects_one_of_the_two_full_held_readings
import Theorems.Thm_APFSeeker_the_early_and_late_guards_are_complementary_on_one_native_history

set_option autoImplicit false

namespace Seeker.Timing247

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

theorem keptOther (t : Room) :
    context89 (after 0 (after 0 t)).2 1 = context89 t.2 1 := by
  have k : ∀ m : Memory, context89 (Knock132.afterMem 0 m) 1 = context89 m 1 := by
    intro m
    rw [Knock132.contextAction,knockAtCtx,Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  exact (k (after 0 t).2).trans (k t.2)

/-- The register at place one is the early sample of place zero.
The two alternatives here are values in the full eight-gate state space. -/
theorem choice (t : Room) (flag : Bool) (h : value (t.2.1 0) = flag)
    (v : context89 t.2 1 = context89 t.2 0) :
    context89 (changed takeWire (after 0 (after 0 t))).2 0 =
      (if flag then context89 t.2 0 else context89 (after 0 (after 0 t)).2 0) ∧
    context89 (changed takeWire (after 0 (after 0 t))).2 1 = context89 t.2 0 := by
  have e := (keptOther t).trans v
  have k : ∀ m : Memory, (Knock132.afterMem 0 m).1 = m.1 := by
    intro m
    funext i
    fin_cases i <;> rfl
  have saved' : (after 0 (after 0 t)).2.1 = t.2.1 := (k (after 0 t).2).trans (k t.2)
  obtain ⟨a,b⟩ := selected (after 0 (after 0 t))
  rw [saved',h,e] at a
  exact ⟨a,b.trans e⟩

theorem clockAt (s t : Room) (flag : Bool) (e : Executes step onset s t)
    (k : charge onset ⊆ keys) (g : t.1 = s.1) (h : stable t)
    (v : context89 t.2 1 = context89 t.2 0) (f : value (t.2.1 0) = flag) :
    let u := changed takeWire (after 0 (after 0 t))
    Executes step timed s u ∧ charge timed ⊆ keys ∧ u.1 = s.1 ∧
    stable u ∧ (view u).1 = aim (view t).1 flag ∧ (view u).2.1 = (view t).1 := by
  intro u
  let l := after 0 (after 0 t)
  have hl : stable l := Knock132.heldAfter 0 (after 0 t).2 (Knock132.heldAfter 0 t.2 h)
  have w := (twoSteps t).1
  obtain ⟨p,c⟩ := wireRun takeWire l
  have toLate : Executes step delay s l :=
    (executes_append step onset twiceHere s l).mpr ⟨t,e,w⟩
  obtain ⟨a,b⟩ := choice t flag f v
  refine ⟨(executes_append step delay (useWire takeWire) s u).mpr ⟨l,toLate,p⟩,?_,g,?_,?_,congrArg readD b⟩
  · rw [timed,delay,charge_append,charge_append]
    exact Finset.union_subset (Finset.union_subset k (twoSteps t).2) c
  · intro i
    fin_cases i
    · change APFPaper5.K1.SideAndRing.held (context89 (changed takeWire (after 0 (after 0 t))).2 0)
      rw [a]
      split
      · exact h 0
      · exact hl 0
    · change APFPaper5.K1.SideAndRing.held (context89 (changed takeWire (after 0 (after 0 t))).2 1)
      rw [b]
      exact h 0
  · change readD (context89 (changed takeWire (after 0 (after 0 t))).2 0) = _
    rw [a,aim]
    split
    · rfl
    · exact Raw243.twiceSelected 0 t.2 h

theorem clock (s : Room) :
    Executes step timed s (take s) ∧ charge timed ⊆ keys ∧ (take s).1 = s.1 ∧
    stable (take s) ∧
    (view (take s)).1 = aim (view (captured s)).1 (tag s) ∧
    (view (take s)).2.1 = (view (captured s)).1 := by
  obtain ⟨e,k,g,h,v,f,_⟩ := enter s
  exact clockAt s (captured s) (tag s) e k g h ((v 1).trans (v 0).symm) f

end Seeker.Timing247
