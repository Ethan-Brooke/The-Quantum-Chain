/-
name: APFVoid_Two_rooms_with_the_same_book_and_marks_and_fields_of_the_same_evenness_on_each_axis_answer_every_word_on_the_three_spent_records_alike
title: Two rooms with the same book and marks and fields of the same evenness on each axis answer every word on the three spent records alike
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 043 and 044, repetition from one load and which meetings the cancellations can count on 096 (Closet void/reach-096 and void/open-096), 23 December 2026, 16:27 and 16:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 commuting, launch, reflected, matching, extra, reverseAxes, response, coordinates, even, all: so every finished run answers alike.
note: P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheSeedOfALoadOnOneAxis
import Theorems.Thm_APFVoid_Two_rooms_with_the_same_book_and_marks_whose_fields_match_read_across_the_other_axis_let_exactly_the_same_words_run_for_words_on_the_three_spent_records
import Definitions.Def_APFVoid_AFieldReadAcrossTheOtherAxis

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3

open APFPaper6.MarkGrid (tickField onlyAt behind ahead)

open APFPaper6.MarkWorld (relay)

open APFPaper6.TwoWays (Joint2 cmul)

open APFPaper6.TwoWaysGrid (JField tickFirst tickSecond swapJ zeroJ gainPair onlyAtJ)

open APFOne APFOne.TurnWriter APFOne.OccupiedFlight

open APFOne.CornerScalar (state joint field num)

open APFOne.LoadedInlet (fly)

open APFOne.TicksBeforePair (site)

open Seeker.FlightSymbol (Slice gain impulse exchange)

open Seeker.Dispatch (keys Room)

open Seeker.Derivation (sameWord flatFinish)

open Seeker.Orbit101 (room101 laps101 lapRun101 lapCharge101 roomAdd101)

open Seeker.Return (satisfies)

open Seeker.Order102 (previous102)

open Seeker.Price086 (bill86)

open Seeker.Reuse116

noncomputable section

namespace Astra.LapTests096

open Seeker.Before117

open Astra.RouteRim096 (firstLap secondLap)

open Astra.ReferenceReach096

open Astra.EmissionMultiplicity (kept)

open Astra.TwoRouteCounts096 (room)

open Astra.RailReference096 (reference signal)

open Astra.JointReading096 (finalRoom)

open Astra.JointFlight096 (Slot code)

private theorem commuting : Function.Commute firstLap secondLap := by
  have atom (a b : Fin 3) : Function.Commute (tickFirst a) (tickSecond b) :=
    TwoWaysGrid.the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order a b
  have all (a : Fin 3) : Function.Commute (tickFirst a) secondLap :=
    (atom a 0).comp_right ((atom a 2).comp_right (atom a 1))
  exact (all 0).comp_left ((all 2).comp_left (all 1))

private theorem launch : kept.1.2 = seed start := by
  change CornerScalar.field _ (onlyAtJ site site TwoWays.singlet) = _
  rw [← CornerScalar.localized]
  rfl

private theorem reflected : ReferenceReach096.flip kept.1.2 = seed (swapJ start) := by
  rw [launch]
  funext p q
  by_cases x : p=site <;> by_cases y : q=site <;>
    simp [ReferenceReach096.flip,seed,onlyAtJ,x,y,swapJ,gainPair,zeroJ]

/-- Seeker's column argument for a localized start and equal parity on one axis. -/
private theorem matching (j : Joint2) (n m t : ℕ) (parity : n%2=m%2) :
    Matches 0 t (secondLap^[n] (seed j)) (secondLap^[m] (seed j)) := by
  intro k _
  have col (d : ℕ) (p : V3) : viewAt 0 k (secondLap^[d] (seed j)) p site =
      joint (gain (d+k)) (seed j p site) := by
    change (fly^[k]) ((fly^[d]) (seed j)) p site = _
    rw [← Function.iterate_add_apply,Nat.add_comm k d]
    exact fullColumn (d+k) j p
  have z : gain (n+k) = (0,0) ↔ gain (m+k) = (0,0) := by
    rw [Seeker.Gain118.zeroIff,Seeker.Gain118.zeroIff]; omega
  by_cases e : gain (n+k) = (0,0)
  · refine ⟨(1,0),(1,0),by decide,by decide,fun p => ?_⟩
    rw [col,col,e,z.mp e]
  · refine ⟨gain (m+k),gain (n+k),mt z.mpr e,e,fun p => ?_⟩
    rw [col,col]
    apply Prod.ext <;> apply Num4.ext <;> simp [joint,num,cmul] <;> ring

private theorem extra (j : Joint2) (a n m t : ℕ) (parity : n%2=m%2) :
    Matches 0 t (firstLap^[a] (secondLap^[n] (seed j))) (firstLap^[a] (secondLap^[m] (seed j))) := by
  induction a with
  | zero => exact matching _ _ _ _ parity
  | succ a ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact firstMotion 0 (firstMotion 2 (firstMotion 1 ih))

private theorem reverseAxes (a b : ℕ) :
    ReferenceReach096.flip (TwoRouteCounts096.field a b)=firstLap^[b] (secondLap^[a] (seed (swapJ start))) := by
  have u : Function.Semiconj ReferenceReach096.flip firstLap secondLap := fun _ => rfl
  have v : Function.Semiconj ReferenceReach096.flip secondLap firstLap := fun _ => rfl
  rw [TwoRouteCounts096.field,u.iterate_right a _,v.iterate_right b _,reflected,
    (commuting.iterate_iterate b a) _]

theorem response (x y : Room) (a b c d : ℕ)
    (L : x.1.2 = TwoRouteCounts096.field a b) (R : y.1.2 = TwoRouteCounts096.field c d)
    (book : x.1.1=y.1.1) (marks : x.2=y.2)
    (ac : a%2=c%2) (bd : b%2=d%2)
    {g : Ctx} (u : Word Fr gTwo g) (pay : charge u ⊆ keys) :
    (∃ z, Executes step u x z) ↔ ∃ z, Executes step u y z := by
  let mid : Room := ((x.1.1,TwoRouteCounts096.field a d),x.2)
  apply Iff.trans (b:=(∃ z, Executes step u mid z))
  · apply sameExecution u x mid pay rfl rfl
    change Matches 0 _ x.1.2 (TwoRouteCounts096.field a d)
    rw [L,TwoRouteCounts096.field,TwoRouteCounts096.field,launch]
    exact extra _ _ _ _ _ bd
  · apply mirrored u mid y pay book marks
    intro t
    change Matches 0 t (ReferenceReach096.flip (TwoRouteCounts096.field a d)) (ReferenceReach096.flip y.1.2)
    rw [R,reverseAxes,reverseAxes]
    exact extra _ _ _ _ _ ac

open Seeker.Lineage091 (move91)

open TwoRouteCounts096 (advance)

theorem coordinates (l : List Slot) :
    finalRoom l=room (reference (l.map code)) (signal (l.map code)) := by
    have first (n : ℕ) : EmissionMultiplicity.state n = room 0 n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change move91 (EmissionMultiplicity.state n) = _
        rw [ih]
        simp only [room,TwoRouteCounts096.field,Function.iterate_zero,id_eq,
          Function.iterate_succ_apply']
        rfl
    have both (m n : ℕ) : (advance true)^[m] (EmissionMultiplicity.state n) = room m n := by
      induction m with
      | zero => exact first n
      | succ m ih => rw [Function.iterate_succ_apply',ih]; simp [advance,room,TwoRouteCounts096.field,Function.iterate_succ_apply']
    exact both _ _

theorem even (l : List Slot) :
    reference (l.map code)%2=0 ∧ signal (l.map code)%2=0 := by
  have e := RailReference096.readout (l.map code)
  unfold reference at *
  omega

theorem all (l r : List Slot) {g : Ctx} (u : Word Fr gTwo g) (pay : charge u ⊆ keys) :
    (∃ z, Executes step u (finalRoom l) z) ↔ ∃ z, Executes step u (finalRoom r) z := by
  rw [coordinates,coordinates]
  exact response (room (reference (l.map code)) (signal (l.map code)))
    (room (reference (r.map code)) (signal (r.map code))) _ _ _ _ rfl rfl rfl rfl ((even l).1.trans (even r).1.symm)
    ((even l).2.trans (even r).2.symm) u pay

end Astra.LapTests096
