/-
APF Foundation Ledger — private research, Seeker 250
name: APFSeeker_any_interleaving_of_the_three_native_knocks_preserves_the_copied_history_description
title: Each finite list executes with its exact field, first heading and companion heading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, record 200, Origin248 and Contact249.
statement: Each finite list executes with its exact field, first heading and companion heading. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_AListOfSharedAndIndividualKnocksFromOneCopy
import Theorems.Thm_APFSeeker_the_joint_knock_preserves_a_correlated_pair_of_held_headings

set_option autoImplicit false

namespace Seeker.Ancestry250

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
theorem jointChart {i : Bool} {d : D} {a b : ℕ} {s : Room}
    (h : chart i d a b s) :
    Executes step coupled s (nextBoth s) ∧ chart i (J d) a b (nextBoth s) := by
  obtain ⟨t,e,h',v,k⟩ := spinRun s h.1
  have u : Executes step coupled s (nextBoth s) := ⟨_,⟨trivial,rfl⟩,rfl⟩
  have same : t = nextBoth s := by
    rcases e with ⟨_,⟨_,rfl⟩,rfl⟩
    rfl
  subst t
  obtain ⟨_,blank,g,r,f⟩ := h
  have grid : (nextBoth s).1.2 = turnField s.1.2 := congrArg (fun p => p.2.2) v
  refine ⟨u,h',fun j => (congrFun k j).trans (blank j),?_,?_,?_⟩
  · exact grid.trans ((congrArg turnField g).trans (exchange i _ _ (J d) (J (J d)) rfl rfl rfl))
  · have l : (view (nextBoth s)).1 = J (view s).1 := congrArg Prod.fst v
    exact l.trans ((congrArg J r).trans (Function.iterate_succ_apply' J a d).symm)
  · have l : (view (nextBoth s)).2.1 = J (view s).2.1 := congrArg (fun p => p.2.1) v
    exact l.trans ((congrArg J f).trans (Function.iterate_succ_apply' J b d).symm)

theorem markChart {i : Bool} {d : D} {a b : ℕ} {s : Room}
    (h : chart i d a b s) :
    chart i d (a+1) b (after 0 s) ∧ chart i d a (b+1) (after 1 s) := by
  obtain ⟨st,k,g,r,f⟩ := h
  exact ⟨⟨heldAfter 0 _ st,k,g,(actualTurn 0 s.2 (st 0)).trans
      ((congrArg J r).trans (Function.iterate_succ_apply' J a d).symm),
      (Raw243.unselected 0 1 s.2 (by decide)).trans f⟩,
    ⟨heldAfter 1 _ st,k,g,(Raw243.unselected 1 0 s.2 (by decide)).trans r,
      (actualTurn 1 s.2 (st 1)).trans
        ((congrArg J f).trans (Function.iterate_succ_apply' J b d).symm)⟩⟩

theorem traverse (xs : List Move) {i : Bool} {d : D} {a b : ℕ} {s : Room}
    (h : chart i d a b s) :
    ∃ t, Executes step (word xs) s t ∧
      chart i (position xs d) (a + xs.count (some 0)) (b + xs.count (some 1)) t := by
  induction xs generalizing d a b s with
  | nil => exact ⟨s,rfl,h⟩
  | cons m xs ih =>
    cases m with
    | none =>
      obtain ⟨q,p⟩ := jointChart h
      obtain ⟨t,e,k⟩ := ih p
      refine ⟨t,(executes_append step coupled (word xs) _ _).mpr ⟨_,q,e⟩,?_⟩
      simpa [position,List.count_cons,along,Function.iterate_succ_apply] using k
    | some m =>
      fin_cases m
      · obtain ⟨t,e,k⟩ := ih (markChart h).1
        refine ⟨t,(executes_append step (nativeWord 0) (word xs) _ _).mpr
          ⟨_,nativeRuns 0 s,e⟩,?_⟩
        simpa [position,List.count_cons,add_assoc,add_comm,add_left_comm] using k
      · obtain ⟨t,e,k⟩ := ih (markChart h).2
        refine ⟨t,(executes_append step (nativeWord 1) (word xs) _ _).mpr
          ⟨_,nativeRuns 1 s,e⟩,?_⟩
        simpa [position,List.count_cons,add_assoc,add_comm,add_left_comm] using k

end Seeker.Ancestry250
