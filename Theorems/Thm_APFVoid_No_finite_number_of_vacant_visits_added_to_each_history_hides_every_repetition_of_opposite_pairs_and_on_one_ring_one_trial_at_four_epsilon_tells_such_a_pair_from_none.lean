/-
name: APFVoid_No_finite_number_of_vacant_visits_added_to_each_history_hides_every_repetition_of_opposite_pairs_and_on_one_ring_one_trial_at_four_epsilon_tells_such_a_pair_from_none
title: No finite number of vacant visits added to each history hides every repetition of opposite pairs, and on one ring one trial at four epsilon tells such a pair from none
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 050, which distinctions survive the held family comparison on 096 (Closet void/held-096), 23 December 2026, 19:31. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 many, noPadding, edge.
note: The list of visits is made from the held experiment and is not carried over by any one physical step. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_RepeatedOppositePairsOfOneReading
import Theorems.Thm_APFVoid_Epsilon_times_the_reading_on_096_is_what_each_question_that_may_be_asked_is_paid_and_at_four_epsilon_the_unreduced_histories_tell_the_size_of_a_family_as_well

set_option autoImplicit false

noncomputable section

namespace Astra.Limit050

open APFPaper1.Continuation APFOne

open APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.K2Readout APFSib.K1OnNRings APFSib.K1FromTheTable

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

open APFBuilder.Derived661 APFBuilder.Derived662

open Lone096 (Tap Tape cell done play val)

open Lone096.Tap

open Divide047 (point atEnd equal)

open Balance046 (together)

open Reading048 (sync signed cancellation)

open ReturnPass096 (blank)

open EmissionMultiplicity (source W)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open JointReading096 (finalRoom)

open LiveRounds096 (three four)

open APFOccupant.RingWords APFOccupant.RingWordsSpread

open Pair050 (line row width join)

variable {n : ℕ}

open Ask050 (witness)

open Later048 (later time)

open LevelTrial096 (portsOf edges)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal)

theorem many (e : ℝ) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)
    (o : Outs n) (m : ℕ) :
    (twins o m).length=2*m ∧ follows e T (twins o m)=follows e T [] := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    exact ⟨by rw [twins,List.length_cons,List.length_cons,ih.1]; omega,
      (Link050.remove e T hT [] (twins o m) o).trans ih.2⟩

/-- Even a family- and question-dependent finite number of empty visits cannot
    hide all repetitions if every original visit has to be kept. -/
theorem noPadding (hn : 0<n) (e : ℝ) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)
    (d : List (Outs n) → MayBeAsked n → ℕ) (o : Outs n) :
    ∃ P, follows e T P=follows e T [] ∧
      atEnd (later (d P (witness n)) (Ask050.run T P (witness n))) ≠
      atEnd (later (d [] (witness n)) (Ask050.run T [] (witness n))) := by
  let m := d [] (witness n)+1
  have a := many e T hT o m
  refine ⟨twins o m,a.2,fun h => ?_⟩
  have l := ((equal _ _).mp h).1
  rw [(time _ _).1,(time _ _).1,Ask050.exactSize,Ask050.exactSize,a.1,
    List.length_nil,zero_mul,zero_mul,add_zero] at l
  have p : 0<m := by unfold m;omega
  have t := Nat.le_mul_of_pos_right (2*m) (show 0<2*m by omega)
  have u := Nat.le_mul_of_pos_right (2*m*(2*m)) hn
  unfold m at *
  omega

theorem edge (T : Outs 1 → List (Hold 1)) (o : Outs 1) :
    let p := Ask050.run T (twins o 1) (witness 1)
    let r := Ask050.run T [] (witness 1)
    Spent096.same 1 (done p) (done r) ∧
    IsGreatest (portsOf (done p) true) 18 ∧ IsGreatest (portsOf (done r) true) 2 ∧
    ∃ q : Bool, let u : W := .single (probe true (diagonal 18) q)
      InClass 2 gTwo source ⟨gTwo,(done p).append u⟩ ∧
      ¬InClass 2 gTwo source ⟨gTwo,(done r).append u⟩ ∧
      (charge ((done p).append u)).card=4 := by
  intro p r
  have x := (edges (Lone096.endAt p)).1
  have y := (edges (Lone096.endAt r)).1
  have hp : p.length=4 := (Ask050.exactSize _ _).trans rfl
  have hr : r.length=0 := (Ask050.exactSize _ _).trans rfl
  rw [List.length_map,hp] at x
  rw [List.length_map,hr] at y
  have a : IsGreatest (portsOf (done p) true) 18 := x
  have b : IsGreatest (portsOf (done r) true) 2 := y
  obtain ⟨q,yes⟩ := a.1
  refine ⟨Balance046.threeSame _ _,a,b,q,yes,?_,?_⟩
  · intro no
    have k := b.2 (show 18 ∈ portsOf (done r) true from ⟨q,no⟩)
    omega
  · have fee := TwoRouteCounts096.probeFee [] true (diagonal 18) q
    rw [charge_append,(TwoRouteCounts096.supplied []).2] at fee
    rw [charge_append,(Lone096.endAt _).2]
    exact fee

end Astra.Limit050
