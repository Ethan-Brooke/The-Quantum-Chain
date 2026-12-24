/-
name: APFVoid_On_096_two_opposite_blocks_of_visits_leave_the_room_that_as_many_vacant_visits_would_whatever_stands_between_them_and_taking_them_out_moves_both_edges_by_eight_for_each
title: On 096 two opposite blocks of visits leave the room that as many vacant visits would, whatever stands between them, and taking them out moves both edges by eight for each
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 052, does the original merge on 096 forget a cancelled pair (Closet void/forget-096), 23 December 2026, 20:22. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 compare, exchange, delete, one.
note: The list of visits is made from the held experiment, and oriented multiplicity is not taken of any record. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoOppositeBlocksWithAMiddleTheSameWithVacantVisitsInTheirPlaceAndWithNothingThere
import Theorems.Thm_APFVoid_On_held_rings_a_controller_on_the_three_paid_keys_that_hides_one_reading_put_in_with_its_opposite_at_four_epsilon_makes_every_list_of_readings_alike_at_every_budget
import Definitions.Def_APFVoid_AFamilyWithAReadingAndItsOppositePutBeforeItAndTheWordAControllerEndsWith

set_option autoImplicit false

noncomputable section

namespace Astra.Vacant052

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

open Balance046 (opposite rev)

open Later048 (later time)

open LevelTrial096 (portsOf)

theorem compare (a b c s : Tape) :
    val (full a b c s)=val (short a b c) ∧ val (slots a b c s)=val (short a b c) ∧
    (full a b c s).length=(short a b c).length+2*s.length ∧
    (slots a b c s).length=(short a b c).length+2*s.length := by
  unfold full slots short
  refine ⟨?_,?_,?_,?_⟩
  · rw [together,together,together,together,(opposite s).2,together,together]
    ring
  · rw [together,together,(time s.length b).2,(time s.length c).2,together,together]
  · simp only [List.length_append,(opposite s).1]
    ring
  · rw [List.length_append,List.length_append,(time s.length b).1,(time s.length c).1,
      List.length_append,List.length_append]
    ring

theorem exchange (a b c s : Tape) :
    finalRoom ((full a b c s).map cell)=finalRoom ((slots a b c s).map cell) ∧
    ∀ C, point C (play (full a b c s))=point C (play (slots a b c s)) ∧
      point C (done (full a b c s))=point C (done (slots a b c s)) := by
  obtain ⟨i,j,u,v⟩ := compare a b c s
  have h : atEnd (full a b c s)=atEnd (slots a b c s) :=
    (equal _ _).mpr ⟨u.trans v.symm,i.trans j.symm⟩
  constructor
  · rw [JointReading096.erased 2 four.ge,List.length_map,List.length_map]
    exact (equal _ _).mp h
  · intro C
    have e := (Live051.before _ _).mpr h C
    exact ⟨e,Watch052.carry e finish⟩

theorem delete (a b c s : Tape) (hs : 0<s.length) :
    point 1 (done (full a b c s))=point 1 (done (short a b c)) ∧
    ¬point 2 (done (full a b c s))=point 2 (done (short a b c)) ∧
    R (full a b c s)=R (short a b c)+8*s.length ∧
    S (full a b c s)=S (short a b c)+8*s.length := by
  obtain ⟨i,_,u,_⟩ := compare a b c s
  have e := Flight047.coordinates (full a b c s)
  have f := Flight047.coordinates (short a b c)
  unfold Flight047.height at e f
  refine ⟨Watch052.delivered.same _ _,fun k => ?_,by omega,by omega⟩
  have n := ((equal _ _).mp k).1
  omega

theorem one :
    val [up,down]=0 ∧ R []=2 ∧ S []=2 ∧ R [up,down]=10 ∧ S [up,down]=10 ∧
    10 ∈ portsOf (done [up,down]) true ∧ 10 ∉ portsOf (done []) true ∧
    ∀ C, point C (done [up,down])=point C (done [rest,rest]) := by
  have p := (LevelTrial096.edges (Lone096.endAt [up,down])).1
  have q := (LevelTrial096.edges (Lone096.endAt [])).1
  have zero : val [up,down]=0 := by
    rw [Balance046.head,Balance046.head,Balance046.nilVal]
    decide +kernel
  exact ⟨zero,rfl,by decide +kernel,rfl,by decide +kernel,
    p.1,fun h => (by decide : ¬(10:ℕ)≤2) (q.2 h),fun C => (exchange [] [] [] [up]).2 C |>.2⟩

end Astra.Vacant052
