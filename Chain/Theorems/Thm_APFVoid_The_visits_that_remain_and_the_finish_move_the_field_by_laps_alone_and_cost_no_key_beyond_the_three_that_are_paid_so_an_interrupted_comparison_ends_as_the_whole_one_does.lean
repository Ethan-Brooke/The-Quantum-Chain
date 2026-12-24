/-
name: APFVoid_The_visits_that_remain_and_the_finish_move_the_field_by_laps_alone_and_cost_no_key_beyond_the_three_that_are_paid_so_an_interrupted_comparison_ends_as_the_whole_one_does
title: The visits that remain and the finish move the field by laps alone and cost no key beyond the three that are paid, so an interrupted comparison ends as the whole one does
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 051, can an earlier answer survive the last member of a merge on 096 (Closet void/early-096), 23 December 2026, 20:03, in the layout of its Standalone051. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 append, turn, changeGrid, visit, endAt, sequence, word, cost, finishMoves.
note: The word is put in once, before the last member, and is the same for all that is compared. The list of visits is made from the held experiment. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheVisitsThatRemainWithTheFinishAndTheLapsTheyMake
import Theorems.Thm_APFVoid_While_a_comparison_on_096_is_live_its_room_is_told_by_how_far_its_reference_and_its_signal_reach_and_it_follows_at_a_budget_of_three_just_what_any_other_live_one_does
import Definitions.Def_APFVoid_TheRoomOfAComparisonWhileItIsLive

set_option autoImplicit false

noncomputable section

namespace Astra.Tail051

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

open HeldPortGate (applyWire)

open CommonLine096 (spin rise)

theorem append {w v : W} {F G : JField → JField} (h : moves w F) (k : moves v G) :
    moves (w.append v) (G ∘ F) := by
  intro x y e
  obtain ⟨s,i,j⟩ := (executes_append step _ _ _ _).mp e
  refine ⟨by rw [(k j).1,(h i).1]; rfl,fun z m => ?_⟩
  obtain ⟨t,a,b⟩ := (h i).2 z m
  obtain ⟨u,c,d⟩ := (k j).2 t b.symm
  exact ⟨u,(executes_append step _ _ _ _).mpr ⟨t,a,c⟩,d⟩

theorem turn : moves (applyWire spin) id := by
  intro x y e
  have a (s : Room) : Executes step (applyWire spin) s (rise s) := ⟨_,⟨trivial,rfl⟩,rfl⟩
  have h := (Seeker.Pair083.reached83 _ e).symm.trans (Seeker.Pair083.reached83 _ (a x))
  subst y
  refine ⟨rfl,fun z m => ⟨_,a z,?_⟩⟩
  exact congrArg (APFMark.Inside.runWire APFMark.Inside.twoModulators.dims spin) m.symm

theorem changeGrid (n : ℕ) (s : Room) :
    (ContactRun096.shift n s).1=(s.1.1,laps n s.1.2) ∧ (ContactRun096.shift n s).2=s.2 := by
  have k : (Seeker.Lineage091.move91^[n] s)=((s.1.1,secondLap^[n] s.1.2),s.2) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
      rfl
  rw [ContactRun096.shift,k]
  exact ⟨rfl,rfl⟩

theorem visit (i : FourChecks096.Site) (b : Option Bool) :
    moves (Selected096.tryOne i b) (laps (Line096.waitFor b)) := by
  intro x y e
  obtain ⟨k,rfl⟩ := (Selected096.move x y i b).mp e
  refine ⟨(changeGrid _ _).1,fun z m => ⟨_,(Selected096.move z _ i b).mpr ⟨?_,rfl⟩,?_⟩⟩
  · have d : data x=data z := by unfold data; rw [m]
    rw [LineWire096.tab,←d]; exact k
  · unfold Selected096.result
    rw [(changeGrid _ _).2,(changeGrid _ _).2]
    unfold NativeGuard096.output HeldPortGate.acted
    simp only [m]

theorem endAt : moves finish id := by
  intro x y e
  obtain ⟨k,rfl⟩ := (LineWire096.endTest x y).mp e
  refine ⟨rfl,fun z m => ⟨_,(LineWire096.endTest z _).mpr ⟨?_,rfl⟩,rfl⟩⟩
  have d : data x=data z := by unfold data; rw [m]
  rw [LineWire096.tab,←d]; exact k

theorem sequence (p : Tape) :
    ∃ F, moves (suffix p) F ∧ ∀ f : JField → JField, (∀ n, Function.Commute f (laps n)) →
      Function.Commute f F := by
  induction p with
  | nil =>
    refine ⟨id,?_,fun _ _ _ => rfl⟩
    intro x y h
    change x=y at h
    subst y
    exact ⟨rfl,fun z m => ⟨z,rfl,m.symm⟩⟩
  | cons i p ih =>
    obtain ⟨F,h,k⟩ := ih
    cases i with
    | up | rest =>
      refine ⟨_,append h (visit _ _),fun f g => (g _).comp_right (k f g)⟩
    | down =>
      refine ⟨_,append (append (append (append (append h turn) (visit _ _)) turn) turn) turn,?_⟩
      intro f g
      exact (g _).comp_right (k f g)

theorem word (p q : Tape) : (play p).append (move q)=done (q++p) := by
  rw [move,done,Divide047.write,Word.append_assoc]

theorem cost (p : Tape) : charge (move p) ⊆ keys := by
  have k := (Lone096.endAt (p++[])).2
  rw [←word,charge_append,Live051.paid] at k
  exact Finset.union_eq_left.mp k

theorem finishMoves (p : Tape) :
    ∃ F, moves (move p) F ∧ ∀ f : JField → JField, (∀ n, Function.Commute f (laps n)) →
      Function.Commute f F := by
  obtain ⟨F,h,k⟩ := sequence p
  exact ⟨F,append h endAt,k⟩

end Astra.Tail051
