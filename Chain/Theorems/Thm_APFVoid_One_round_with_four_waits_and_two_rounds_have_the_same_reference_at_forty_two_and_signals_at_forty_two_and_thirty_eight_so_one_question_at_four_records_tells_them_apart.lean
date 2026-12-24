/-
name: APFVoid_One_round_with_four_waits_and_two_rounds_have_the_same_reference_at_forty_two_and_signals_at_forty_two_and_thirty_eight_so_one_question_at_four_records_tells_them_apart
title: One round with four waits and two rounds have the same reference at forty two and signals at forty two and thirty eight, so one question at four records tells them apart
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 043 and 044, repetition from one load and which meetings the cancellations can count on 096 (Closet void/reach-096 and void/open-096), 23 December 2026, 16:27 and 16:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 bindAt, edges, equalsZero, spot, measuredHere, sizes, kept, single: at three records what can follow is the same.
note: P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_RoundsWithWaitsOnTheComparingLoad
import Theorems.Thm_APFVoid_Which_later_runs_of_meetings_bring_the_sign_to_nought_gives_how_often_each_of_the_four_pairs_was_met_and_two_histories_agree_on_it_just_when_one_reorders_the_other
import Definitions.Def_APFVoid_TheFourSettingsOfTheComparingLoadAndTheNoughtsAHistoryHasWithEveryLaterRun

set_option autoImplicit false

noncomputable section

namespace Astra.LevelTrial096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open OpenContact096

open JointFlight096 (Slot code)

open RailReference096 (reference signal)

open SameStop096 (Ends coast)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal)

theorem bindAt {w : W} {l : List Slot} (h : Ends w l) :
    portsOf w=JointReading096.observations 2 l := by
  funext way
  ext n
  exact exists_congr fun q => SameStop096.same h (JointFlight096.whole _) rfl 2 _

theorem edges {w : W} {l : List Slot} (h : Ends w l) :
    IsGreatest (portsOf w true) (2+4*l.length) ∧
    IsGreatest (portsOf w false) (signal (l.map code)) ∧
    (signal (l.map code):ℤ) = (2+4*(l.length:ℤ))+2*measured 2 l := by
  rw [bindAt h]
  refine ⟨?_,JointReading096.last 2 four.ge _ false,?_⟩
  · simpa only [if_true,reference,List.length_map] using JointReading096.last 2 four.ge l true
  · rw [measured,JointReading096.transfer,(RailReading096.decoded 2 four.ge _).1]
    have k := RailReference096.readout (l.map code)
    rw [reference,List.length_map] at k
    omega

theorem equalsZero (t : Trace) (x y : Family) :
    cancels t x y ↔ sSup (ports t x y true)=sSup (ports t x y false) := by
  have k := edges (Diagonal096.completes t x y)
  change read t x y=0 ↔ sSup (portsOf (finished t x y) true)=sSup (portsOf (finished t x y) false)
  rw [bind,k.1.csSup_eq,k.2.1.csSup_eq]
  have e := k.2.2
  omega

theorem spot (n k : ℕ) : Ends (padded n k) (cells n k) :=
  SameStop096.coasts (Diagonal096.completes _ _ _) k

theorem measuredHere (n k : ℕ) :
    measured 2 (cells n k) = 2-2*(n:ℤ) := by
  have z : read (play n) load load = 2-2*(n:ℤ) := by
    change VoidCounts096.skew a (List.replicate 2 a ++ visits n) = _
    rw [VoidCounts096.splitAt,VoidCounts096.plus,VoidCounts096.formula,
      LiveRounds096.number,LiveRounds096.each]; omega
  rw [bind,JointReading096.decoded 2 four.ge] at z
  rw [JointReading096.decoded 2 four.ge,cells,List.map_append,List.sum_append,
    List.map_replicate,z]
  simp [unit]

theorem sizes (n k : ℕ) :
    IsGreatest (portsOf (padded n k) true) (10+16*n+4*k) ∧
    IsGreatest (portsOf (padded n k) false) (14+12*n+4*k) := by
  have q := edges (spot n k)
  have len : (cells n k).length = k+(2+4*n) := by
    simp [cells,slots,play,LiveRounds096.number]; omega
  have e := q.2.2
  rw [measuredHere,len] at e
  have a := q.1
  rw [len,show 2+4*(k+(2+4*n))=10+16*n+4*k by omega] at a
  have b := q.2.1
  rw [show signal ((cells n k).map code)=14+12*n+4*k by omega] at b
  exact ⟨a,b⟩

theorem kept (n k : ℕ) :
    Seeker.Persistence307.paid 1
      (each_distinction_of_the_one_world_is_fixed_by_what_can_follow 1 (by norm_num))
      source (padded n k) (finalRoom (cells n k)) := by
  have h := spot n k
  refine Seeker.Persistence307.budget le_rfl _ h.1 (Spent096.task (l:=cells n k) rfl ?_ _ _) h.2
  unfold Written096.markedHere
  rw [ContactRun096.booked]
  exact Written096.initial

/-- The two histories have the same reference. Their signal has different
    reach. The guard of a single fixed original probe separates them. -/
theorem single :
    Spent096.same 1 (padded 1 4) (padded 2 0) ∧
    IsGreatest (portsOf (padded 1 4) true) 42 ∧
    IsGreatest (portsOf (padded 2 0) true) 42 ∧
    IsGreatest (portsOf (padded 1 4) false) 42 ∧
    IsGreatest (portsOf (padded 2 0) false) 38 ∧
    ∃ q : Bool, let u : W := .single (probe false (diagonal (-42)) q)
      InClass 2 gTwo source ⟨gTwo,(padded 1 4).append u⟩ ∧
      ¬InClass 2 gTwo source ⟨gTwo,(padded 2 0).append u⟩ ∧
      (charge ((padded 1 4).append u)).card=4 := by
  have x : IsGreatest (portsOf (padded 1 4) false) 42 := (sizes 1 4).2
  have y : IsGreatest (portsOf (padded 2 0) false) 38 := (sizes 2 0).2
  obtain ⟨q,yes⟩ := x.1
  refine ⟨(Spent096.terminal (spot 1 4) (spot 2 0) 1 three.ge).mpr
    (.inl (by rw [three]; norm_num)),(sizes 1 4).1,(sizes 2 0).1,x,y,q,yes,?_,?_⟩
  · intro no
    have h := y.2 (show 42 ∈ portsOf (padded 2 0) false from ⟨q,no⟩)
    omega
  · have fee := TwoRouteCounts096.probeFee [] false (diagonal (-42)) q
    rw [OccupiedFlight.charge_append,(TwoRouteCounts096.supplied []).2] at fee
    rw [OccupiedFlight.charge_append,(spot 1 4).2]
    exact fee

end Astra.LevelTrial096
