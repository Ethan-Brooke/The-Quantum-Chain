/-
name: APFVoid_A_word_on_the_three_paid_keys_put_into_two_comparisons_that_end_at_the_same_reach_either_is_told_by_nothing_after_or_leaves_the_two_alike_to_every_paid_continuation
title: A word on the three paid keys put into two comparisons that end at the same reach either is told by nothing after or leaves the two alike to every paid continuation
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 051, can an earlier answer survive the last member of a merge on 096 (Closet void/early-096), 23 December 2026, 20:03, in the layout of its Standalone051. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 path, noExtra, either, preserves.
note: The word is put in once, before the last member, and is the same for all that is compared. The list of visits is made from the held experiment. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_WhenAWordPutInCanBeRunOnTwoComparisonsAndWhenNothingAfterTellsIt
import Theorems.Thm_APFVoid_A_word_on_096_that_writes_nothing_on_the_grid_moves_the_field_by_a_motion_that_goes_with_every_lap_of_the_reference_and_of_the_signal_whatever_the_word_does
import Theorems.Thm_APFVoid_A_word_put_into_a_comparison_on_096_before_its_last_visits_is_charged_the_three_paid_keys_and_its_own_and_what_remains_runs_on_from_the_live_cut_as_before
import Definitions.Def_APFVoid_HowAWordThatWritesNothingMovesTheField
import Definitions.Def_APFVoid_AComparisonWithAWordPutInBeforeItsLastVisits

set_option autoImplicit false

noncomputable section

namespace Astra.Exclude051

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open Lone096 (Tap Tape add play done val cell)

open Lone096.Tap

open Divide047 (point atEnd equal)

open Balance046 (together)

open JointReading096 (finalRoom)

open LineWire096 (finish)

open LiveRounds096 (three four)

open Local046 (suffix)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal firstLap secondLap)

open TwoWaysGrid (JField tickFirst tickSecond)

open Reopen096 (Live)

open SingleReturn096 (single)

open Sweep096 (back)

open NativeGuard096 (data)

open Flight047 (R S)

open Erase047 (writes)

open Seeker.Cells151 (residual)

open Insert051 (insert price exit)

open Live051 (mid)

open Tail051 (move)

theorem path (p q : Tape) (w : W) (x : Room)
    (h : Executes step (Insert051.insert w p q) source x) (k : ¬writes w) :
    x.1=((finalRoom ((q++p).map cell)).1.1,
      Flow051.motion w (finalRoom ((q++p).map cell)).1.2) ∧ x.2=EmissionMultiplicity.kept.2 := by
  obtain ⟨s,a,b⟩ := (executes_append step _ _ _ _).mp h
  obtain ⟨t,u,v⟩ := (executes_append step _ _ _ _).mp b
  obtain ⟨s',r,_⟩ := Live051.track p
  have eq : s.1=(mid p).1 :=
    (congrArg Prod.fst ((Seeker.Pair083.reached83 _ a).symm.trans
      (Seeker.Pair083.reached83 _ r.1))).trans r.2.2.1
  obtain ⟨F,d,j⟩ := Tail051.finishMoves q
  have M : Function.Commute (Flow051.motion w) F := j _ (Flow051.push w)
  have m := Flow051.action w u k
  constructor
  · rw [(d v).1,(d (exit p q)).1,m.1,m.2,eq]
    exact Prod.ext rfl (M _).symm
  · obtain ⟨z,_,f⟩ := (executes_append step _ _ _ _).mp v
    rw [((LineWire096.endTest _ _).mp f).2]

theorem noExtra (w : W) (k : ¬writes w) (p q r s : Tape)
    (l : admits w p q) (m : admits w r s) (e : atEnd (q++p)=atEnd (s++r)) (C : NNReal) :
    point C (Insert051.insert w p q)=point C (Insert051.insert w r s) := by
  obtain ⟨x,a⟩ := l
  obtain ⟨y,b⟩ := m
  have h : finalRoom ((q++p).map cell)=finalRoom ((s++r).map cell) := by
    rw [JointReading096.erased 2 four.ge,List.length_map,List.length_map]
    exact (equal _ _).mp e
  have eq : x=y := by
    apply Prod.ext
    · rw [(path _ _ _ _ a k).1,(path _ _ _ _ b k).1,h]
    · exact (path _ _ _ _ a k).2.trans (path _ _ _ _ b k).2.symm
  subst y
  apply (Divide047.paid _ _ _).mpr
  intro g u
  have cut (d : W) (ex : Executes step d source x) :
      (∃ y, Executes step (d.append u) source y) ↔ ∃ y, Executes step u x y := by
    constructor
    · rintro ⟨z,f⟩
      obtain ⟨t,i,j⟩ := (executes_append step _ _ _ _).mp f
      rw [(Seeker.Pair083.reached83 _ i).symm.trans (Seeker.Pair083.reached83 _ ex)] at j
      exact ⟨_,j⟩
    · rintro ⟨z,f⟩
      exact ⟨z,(executes_append step _ _ _ _).mpr ⟨_,ex,f⟩⟩
  refine and_congr ((cut _ a).trans (cut _ b).symm) ?_
  change calibration gTwo (charge ((Insert051.insert w p q).append u)) ≤ cap C gTwo ↔
    calibration gTwo (charge ((Insert051.insert w r s).append u)) ≤ cap C gTwo
  rw [charge_append,charge_append,price,price]

theorem either (w : W) (k : charge w ⊆ keys) :
    dead w ∨ ∀ p q r s : Tape, admits w p q → admits w r s →
      atEnd (q++p)=atEnd (s++r) → ∀ C,
      point C (Insert051.insert w p q)=point C (Insert051.insert w r s) := by
  by_cases h : writes w
  · exact .inl (fun p r => Budget051.collapse p r w k h)
  · exact .inr (noExtra w h)

/-- One remaining difference on the same continuation suffices. -/
theorem preserves {w : W} (pay : charge w ⊆ keys)
    {t v u : Tape} {D : NNReal}
    (old : point D (Insert051.insert w t u) ≠ point D (Insert051.insert w v u))
    (p q r s : Tape) (l : admits w p q) (m : admits w r s)
    (e : atEnd (q++p)=atEnd (s++r)) (C : NNReal) :
    point C (Insert051.insert w p q)=point C (Insert051.insert w r s) := by
  rcases either w pay with bad|good
  · apply False.elim
    apply old
    apply (Divide047.paid _ _ _).mpr
    intro g i
    have a := ((Divide047.paid _ _ _).mp (bad t v D)) ((move u).append i)
    unfold Insert051.insert
    simp only [Word.append_assoc] at a ⊢
    exact a
  · exact good _ _ _ _ l m e C

end Astra.Exclude051
