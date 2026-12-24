/-
name: APFVoid_After_the_exchange_of_one_with_two_the_two_ways_of_making_up_the_same_total_stand_apart_and_one_question_of_the_signal_at_seventy_four_tells_them_at_four_records
title: After the exchange of one with two the two ways of making up the same total stand apart, and one question of the signal at seventy four tells them at four records
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 046, one encounter, a vacant visit and the empty history on 096 (Closet void/primitive-096), 23 December 2026, 17:59. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 size, actual, mismatch, failure, visible, readback.
note: P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_OneAndOneAndTwoAndNoughtAfterTheExchange
import Theorems.Thm_APFVoid_A_history_of_visits_that_passes_the_three_reversal_noughts_gives_the_fourth_exactly_when_its_filled_pair_alone_reads_as_one_visit_made_up_with_vacant_ones
import Theorems.Thm_APFVoid_At_eight_visits_a_relabelling_that_changes_one_with_two_and_undoes_itself_keeps_every_cancelling_of_two_parts_and_is_not_a_turn_of_the_whole
import Definitions.Def_APFVoid_AChangeThatBringsOneVisitMadeUpWithVacantOnesToTheReadingOfAFilledPairInAHistory
import Definitions.Def_APFVoid_TheExchangeOfOneWithTwoOnSignedNumbersAndOnWordsOfEightVisits

set_option autoImplicit false

noncomputable section

namespace Astra.Separation046

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open Line096 (Line Try Pass stop obs arm pair enabled permits)

open LineWire096 (tab finish)

open JointFlight096 (Slot)

open JointReading096 (grid)

open Written096 (markedHere)

open Selected096 (Cut)

open Complete096 (input)

open SameStop096 (Ends)

open Lone096 (Tap Tape cell done val)

open Lone096.Tap

open Balance046 (same exactSame together stretch value rev opposite)

open ReturnPass096 (blank)

open Exchange046 (alt first)

open Compare046 (afterMerge)

open LevelTrial096 (portsOf edges)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal)

theorem size (i : ℕ) (h : i≤8) : (piece i).length=8 :=
  (Exchange046.size (Balance046.length h)).1

theorem actual : Isolated046.supplies (visits 2) alt ∧
    RoundVoid096.reversals (visits 2) ∧ ¬RoundVoid096.check (visits 2) := by
  refine ⟨?_,(Rounds096.balanced 2 four.ge _).mpr
    ⟨2,LiveRounds096.number 2,LiveRounds096.each 2⟩,UnitVoid096.undoesButMisses.2.2.2⟩
  unfold Isolated046.supplies
  rw [Isolated046.sameRoom,LiveRounds096.number,LiveRounds096.each]
  exact ⟨size 1 (by decide),(first 1 (by decide)).trans (by decide +kernel)⟩

theorem mismatch : (twiceOne.length=16 ∧ val twiceOne=4) ∧
    (twoBlank.length=16 ∧ val twoBlank=1) := by
  have h1 : val (piece 1)=2 := (first 1 (by decide)).trans (by decide +kernel)
  have h2 : val (piece 2)=1 := (first 2 (by decide)).trans (by decide +kernel)
  have h0 : val (piece 0)=0 := (first 0 (by decide)).trans (by decide +kernel)
  rw [twiceOne,twoBlank,List.length_append,List.length_append,size 1 (by decide),
    size 2 (by decide),size 0 (by decide),together,together,h1,h2,h0]; decide

theorem failure :
    same (stretch 8 1++stretch 8 1) (stretch 8 2++stretch 8 0) ∧
    ¬same twiceOne twoBlank ∧ ¬afterMerge 8 alt ∧
    ¬blank (done (Compare046.twice alt 8 1)) := by
  have k : same (stretch 8 1++stretch 8 1) (stretch 8 2++stretch 8 0) :=
    Compare046.split 8 1 (by decide)
  have bad : ¬same twiceOne twoBlank := by
    rw [exactSame,mismatch.1.2,mismatch.2.2]; simp
  refine ⟨k,bad,fun h => bad (h _ _ _ _ (Balance046.length (by decide : 1≤8))
    (Balance046.length (by decide : 1≤8)) (Balance046.length (by decide : 2≤8))
    (Balance046.length (by decide : 0≤8)) k),?_⟩
  rw [Compare046.test,first 1 (by decide),first (2*1) (by decide)]
  decide +kernel

theorem visible {p : Tape} (h : p.length=16) (j : ℕ)
    (v : (66:ℤ)+2*val p=j) :
    IsGreatest (portsOf (done p) true) 66 ∧ IsGreatest (portsOf (done p) false) j := by
  obtain ⟨l,r,e⟩ := edges (Lone096.endAt p)
  rw [List.length_map,h] at l e
  change (66:ℤ)+2*measured 2 (p.map cell)=j at v
  have q : RailReference096.signal ((p.map cell).map JointFlight096.code)=j := by omega
  rw [q] at r
  exact ⟨l,r⟩

theorem readback :
    Spent096.same 1 (done twiceOne) (done twoBlank) ∧
    IsGreatest (portsOf (done twiceOne) true) 66 ∧
    IsGreatest (portsOf (done twoBlank) true) 66 ∧
    IsGreatest (portsOf (done twiceOne) false) 74 ∧
    IsGreatest (portsOf (done twoBlank) false) 68 ∧
    ∃ q : Bool, let u : W := .single (probe false (diagonal (-74)) q)
      InClass 2 gTwo source ⟨gTwo,(done twiceOne).append u⟩ ∧
      ¬InClass 2 gTwo source ⟨gTwo,(done twoBlank).append u⟩ ∧
      (charge ((done twiceOne).append u)).card=4 := by
  have x := visible mismatch.1.1 74 (by rw [mismatch.1.2];decide)
  have y := visible mismatch.2.1 68 (by rw [mismatch.2.2];decide)
  obtain ⟨q,yes⟩ := x.2.1
  refine ⟨Balance046.threeSame _ _,x.1,y.1,x.2,y.2,q,yes,?_,?_⟩
  · intro no
    have e := y.2.2 (show 74 ∈ portsOf (done twoBlank) false from ⟨q,no⟩)
    omega
  · have fee := TwoRouteCounts096.probeFee [] false (diagonal (-74)) q
    rw [charge_append,(TwoRouteCounts096.supplied []).2] at fee
    rw [charge_append,(Lone096.endAt _).2]
    exact fee

end Astra.Separation046
