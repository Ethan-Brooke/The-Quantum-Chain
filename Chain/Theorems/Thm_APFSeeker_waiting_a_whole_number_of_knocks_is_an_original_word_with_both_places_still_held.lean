/-
APF Foundation Ledger — private research, Seeker 247
name: APFSeeker_waiting_a_whole_number_of_knocks_is_an_original_word_with_both_places_still_held
title: Each delay executes on the copied pair using only the original keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Past245 and Read246.
statement: Each delay executes on the copied pair using only the original keys. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_relative_heading_requires_one_wait_modulo_four
import Definitions.Def_APFSeeker_TheEarlierGridCornerAndTheSingleRingDelay
import Theorems.Thm_APFSeeker_the_captured_sign_selects_a_held_pair_on_one_common_prefix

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

theorem runDelay (n : ℕ) :
    charge (waitFor n) ⊆ keys ∧
    ∀ x : Room, stable x → ∃ t : Room,
      Executes step (waitFor n) x t ∧ stable t ∧ t.1 = x.1 ∧
      (view t).1 = J^[n] (view x).1 ∧ (view t).2.1 = (view x).2.1 := by
  induction n with
  | zero =>
    exact ⟨Finset.empty_subset _,fun x h => ⟨x,rfl,h,rfl,rfl,rfl⟩⟩
  | succ n ih =>
    rw [waitFor]
    refine ⟨?_,?_⟩
    · rw [charge_append]
      exact Finset.union_subset ih.1 (Knock132.nativeCost 0)
    intro x h
    obtain ⟨t,a,b,c,d,e⟩ := ih.2 x h
    refine ⟨after 0 t,(executes_append step (waitFor n) (nativeWord 0) x (after 0 t)).mpr
      ⟨t,a,Knock132.nativeRuns 0 t⟩,Knock132.heldAfter 0 t.2 b,c,?_,?_⟩
    · rw [Function.iterate_succ_apply',← d]
      exact Source241.actualTurn 0 t.2 (b 0)
    · exact (Raw243.unselected 0 1 t.2 (by decide)).trans e

theorem waiting (n : ℕ) (s : Room) :
    ∃ u z : Room, Executes step (pause n) s u ∧ stable u ∧
      Executes step twiceHere u z ∧ stable z ∧ z.1 = s.1 ∧
      Executes step (delayed n) s z ∧ charge (delayed n) ⊆ keys ∧
      (∀ i : Bool, fitsInput (pairOf (native u.2) (native z.2)) i ↔
        n % 4 = if i then 0 else 2) := by
  obtain ⟨a,b,c,d,f,_⟩ := enter s
  obtain ⟨k,w⟩ := runDelay n
  obtain ⟨u,e,h,g,j,l⟩ := w (captured s) d
  obtain ⟨z,y,hz,gz,_,eq⟩ := twoRun u h
  have p := (executes_append step onset (waitFor n) s u).mpr ⟨_,a,e⟩
  refine ⟨u,z,p,h,y,hz,gz.trans (g.trans c),
    (executes_append step (pause n) twiceHere s z).mpr ⟨u,p,y⟩,?_,?_⟩
  · rw [delayed,pause,charge_append,charge_append]
    exact Finset.union_subset (Finset.union_subset b k) (twoSteps u).2
  · intro i
    have du : (view (captured s)).2.1 = (view (captured s)).1 :=
      congrArg readD ((f 1).trans (f 0).symm)
    rw [eq,j,l,du]
    exact waitIff _ _ _

end Seeker.Timing247
