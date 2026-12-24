/-
name: APFVoid_With_the_reference_brought_to_thirty_eight_in_both_one_question_of_the_signal_at_forty_tells_two_rounds_from_one_at_four_records_and_nothing_does_at_three
title: With the reference brought to thirty eight in both, one question of the signal at forty tells two rounds from one at four records, and nothing does at three
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 045, the fourth nought and a single turned pair on 096 (Closet void/fourth-096), 23 December 2026, 17:14. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 reaches, matched, one, forty.
note: P10 is not claimed derived. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_With_one_place_filled_on_each_side_a_turn_of_both_cards_and_one_more_meeting_of_that_pair_give_nought_exactly_when_no_further_round_was_made
import Definitions.Def_APFVoid_TheLoadOfOnePlaceOnEachSideItsTurnedFormAndTheTestOfOneMoreMeeting

set_option autoImplicit false

noncomputable section

namespace Astra.OneProbe096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace a)

open JointReading096 (finalRoom measured unit)

open LiveRounds096 (three four block)

open Line096 (Pass)

open Complete096 (input)

open SingleReturn096 (test result single trial)

open SameStop096 (Ends coast)

open LevelTrial096 (portsOf edges)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal)

/-- Compare every further finite trace to the single sweep, matching the
    reference by neutral flights after the short run has ended. -/
theorem reaches {p e} (h : Pass (input single single) p e) (t : Trace) (k : ℕ) :
    IsGreatest (portsOf (coast (test p t) k) true) (22+4*(t.length+k)) ∧
    IsGreatest (portsOf (coast (test p t) k) false) (22+4*(t.length+k)+2*t.count a) := by
  have z := edges (SameStop096.coasts (trial h t) k)
  have len : (List.replicate k none ++ result t).length = 5+(t.length+k) := by
    rw [List.length_append,List.length_replicate,result,List.length_cons,
      Diagonal096.slots,List.length_map,List.length_append,show block.length=4 by rfl]
    omega
  have amt : measured 2 (List.replicate k none ++ result t)=(t.count a:ℤ) := by
    have s := SingleReturn096.amount t
    rw [UnitVoid096.atOne,List.count_append,show block.count a=1 by decide +kernel] at s
    rw [JointReading096.decoded 2 four.ge] at s
    rw [JointReading096.decoded 2 four.ge,List.map_append,List.sum_append,List.map_replicate,s]
    simp [unit]
  obtain ⟨left,right,eq⟩ := z
  rw [len,amt] at eq
  rw [len,show 2+4*(5+(t.length+k))=22+4*(t.length+k) by omega] at left
  have edgeEq : RailReference096.signal (List.map JointFlight096.code (List.replicate k (none : JointFlight096.Slot) ++ result t)) =
      22+4*(t.length+k)+2*t.count a := by omega
  rw [edgeEq] at right
  exact ⟨left,right⟩

theorem matched {p e} (h : Pass (input single single) p e) (t : Trace) :
    let short := coast (test p []) t.length
    let long := test p t
    let m := 22+4*t.length
    Spent096.same 1 short long ∧
    IsGreatest (portsOf short true) m ∧ IsGreatest (portsOf long true) m ∧
    IsGreatest (portsOf short false) m ∧ IsGreatest (portsOf long false) (m+2*t.count a) := by
  have first := reaches h [] t.length
  simp only [List.length_nil,Nat.zero_add,List.count_nil,Nat.mul_zero,Nat.add_zero] at first
  have next := reaches h t 0
  simp only [Nat.add_zero,coast] at next
  exact ⟨(Spent096.terminal (SameStop096.coasts (trial h []) t.length) (trial h t) 1 three.ge).mpr
    (.inl (by rw [three]; norm_num)),first.1,next.1,first.2,next.2⟩

theorem one {p e} (h : Pass (input single single) p e) (t : Trace) (extra : 0<t.count a) :
    let m := 22+4*t.length+2*t.count a
    ∃ q : Bool, let u : W := .single (probe false (diagonal (-(m:ℤ))) q)
      InClass 2 gTwo source ⟨gTwo,(test p t).append u⟩ ∧
      ¬InClass 2 gTwo source ⟨gTwo,(coast (test p []) t.length).append u⟩ ∧
      (charge ((test p t).append u)).card=4 := by
  obtain ⟨_,_,_,small,large⟩ := matched h t
  obtain ⟨q,yes⟩ := large.1
  refine ⟨q,yes,?_,?_⟩
  · intro no
    have v := small.2 (show 22+4*t.length+2*t.count a ∈
      portsOf (coast (test p []) t.length) false from ⟨q,no⟩)
    omega
  · have fee := TwoRouteCounts096.probeFee [] false
      (diagonal (-((22+4*t.length+2*t.count a:ℕ):ℤ))) q
    rw [charge_append,(TwoRouteCounts096.supplied []).2] at fee
    rw [charge_append,(trial h t).2]
    exact fee

theorem forty {p e} (h : Pass (input single single) p e) :
    ∃ q : Bool, let u : W := .single (probe false (diagonal (-40)) q)
      InClass 2 gTwo source ⟨gTwo,(test p block).append u⟩ ∧
      ¬InClass 2 gTwo source ⟨gTwo,(coast (test p []) 4).append u⟩ ∧
      (charge ((test p block).append u)).card=4 := by
  exact one h block (by decide +kernel)

end Astra.OneProbe096
