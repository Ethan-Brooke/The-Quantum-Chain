/-
name: APFVoid_A_word_on_096_that_writes_nothing_on_the_grid_moves_the_field_by_a_motion_that_goes_with_every_lap_of_the_reference_and_of_the_signal_whatever_the_word_does
title: A word on 096 that writes nothing on the grid moves the field by a motion that goes with every lap of the reference and of the signal, whatever the word does
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 051, can an earlier answer survive the last member of a merge on 096 (Closet void/early-096), 23 December 2026, 20:03, in the layout of its Standalone051. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 action, slide, commute, push.
note: The word is put in once, before the last member, and is the same for all that is compared. The list of visits is made from the held experiment. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_HowAWordThatWritesNothingMovesTheField
import Theorems.Thm_APFVoid_While_a_comparison_on_096_is_live_its_room_is_told_by_how_far_its_reference_and_its_signal_reach_and_it_follows_at_a_budget_of_three_just_what_any_other_live_one_does
import Definitions.Def_APFVoid_TheRoomOfAComparisonWhileItIsLive

set_option autoImplicit false

noncomputable section

namespace Astra.Flow051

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

theorem action {g j : Ctx} (w : Word Fr g j) {x : St g} {y : St j}
    (ex : Executes step w x y) (h : ¬writes w) :
    y.1.1=x.1.1 ∧ y.1.2=motion w x.1.2 := by
  induction w with
  | nil =>
    change x=y at ex
    subst y
    exact ⟨rfl,rfl⟩
  | @cons g i j f w ih =>
    obtain ⟨z,⟨_,rfl⟩,k⟩ := ex
    have a := ih k (fun u => h (.inr u))
    rw [a.1,a.2,motion,Function.comp_apply]
    cases f with
    | marks | knockBoth => exact ⟨rfl,rfl⟩
    | grid _ b =>
      cases b with
      | mk | mkPair => exact (h (.inl trivial)).elim
      | rd | rdPair | tick1 | tick2 => exact ⟨rfl,rfl⟩

theorem slide {g j : Ctx} (a : Fr g j) (v : JField) :
    unit a (cycle tickFirst g.1.1 v)=cycle tickFirst j.1.1 (unit a v) ∧
    unit a (cycle tickSecond g.1.2 v)=cycle tickSecond j.1.2 (unit a v) := by
  have commute (i k : Fin 3) : Function.Commute (tickFirst i) (tickSecond k) :=
    TwoWaysGrid.the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order i k
  cases a with
  | marks => exact ⟨rfl,rfl⟩
  | knockBoth c =>
    have p (i : Fin 3) : turnField (cycle tickFirst i v)=cycle tickFirst i (turnField v) := by
      fin_cases i
      · exact (Seeker.Source242.moveTurn 3 0 (0,0) v).symm
      · exact (Seeker.Source242.moveTurn 3 0 (1,0) v).symm
      · exact (Seeker.Source242.moveTurn 3 0 (2,0) v).symm
    have q (i : Fin 3) : turnField (cycle tickSecond i v)=cycle tickSecond i (turnField v) := by
      fin_cases i
      · exact (Seeker.Source242.moveTurn 0 3 (0,0) v).symm
      · exact (Seeker.Source242.moveTurn 0 3 (0,1) v).symm
      · exact (Seeker.Source242.moveTurn 0 3 (0,2) v).symm
    exact ⟨p c.1,q c.2⟩
  | @grid c c' m b =>
    cases b with
    | rd | rdPair | mk | mkPair => exact ⟨rfl,rfl⟩
    | tick1 =>
      constructor
      · obtain ⟨i,k⟩ := c
        fin_cases i <;> rfl
      · exact ((commute (c.1+1) c.2).comp_right ((commute (c.1+1) (c.2+2)).comp_right
          (commute (c.1+1) (c.2+1)))) v
    | tick2 =>
      constructor
      · exact ((commute c.1 (c.2+1)).symm.comp_right ((commute (c.1+2) (c.2+1)).symm.comp_right
          (commute (c.1+1) (c.2+1)).symm)) v
      · obtain ⟨i,k⟩ := c
        fin_cases k <;> rfl

theorem commute {g j : Ctx} (w : Word Fr g j) (v : JField) :
    motion w (cycle tickFirst g.1.1 v)=cycle tickFirst j.1.1 (motion w v) ∧
    motion w (cycle tickSecond g.1.2 v)=cycle tickSecond j.1.2 (motion w v) := by
  induction w generalizing v with
  | nil => exact ⟨rfl,rfl⟩
  | cons f w ih =>
    simp only [motion,Function.comp_apply,(slide f v).1,(slide f v).2]
    exact ih (unit f v)

theorem push (w : W) (n : ℕ) : Function.Commute (motion w) (shift n) := by
  have a : Function.Commute (motion w) firstLap := fun v => (commute w v).1
  have b : Function.Commute (motion w) secondLap := fun v => (commute w v).2
  exact (a.iterate_right 4).comp_right (b.iterate_right n)

end Astra.Flow051
