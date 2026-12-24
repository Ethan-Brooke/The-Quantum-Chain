/-
name: APFVoid_A_vacant_visit_reaches_six_on_the_reference_where_no_visit_reaches_two_and_leaving_out_the_vacant_visits_or_doubling_every_visit_each_breaks_one_of_the_two_conditions
title: A vacant visit reaches six on the reference where no visit reaches two, and leaving out the vacant visits or doubling every visit each breaks one of the two conditions
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 046, one encounter, a vacant visit and the empty history on 096 (Closet void/primitive-096), 23 December 2026, 17:59. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 reference, answer, both, preserved, deletion, short.
note: One question at four records tells the two apart, and none at three. P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheReplyThatLeavesOutVacantVisitsAndTheReplyThatDoublesEveryVisit
import Theorems.Thm_APFVoid_With_one_fixed_reply_to_each_kind_of_visit_the_one_visit_is_carried_to_a_history_and_a_vacant_visit_kept_apart_from_none_exactly_when_the_fourth_nought_holds
import Theorems.Thm_APFVoid_After_the_exchange_of_one_with_two_the_two_ways_of_making_up_the_same_total_stand_apart_and_one_question_of_the_signal_at_seventy_four_tells_them_at_four_records
import Definitions.Def_APFVoid_OneFixedReplyForEachKindOfVisitAndTheWordItMakes
import Definitions.Def_APFVoid_OneAndOneAndTwoAndNoughtAfterTheExchange

set_option autoImplicit false

noncomputable section

namespace Astra.Vacancy046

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

open Local046 (Rule act)

open Isolated046 (supplies)

open LevelTrial096 (portsOf edges)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal)

/-- Both have zero signed response. The original reference distinguishes
    a vacant encounter from no encounter. -/
theorem reference :
    blank (done [rest]) ∧ blank (done []) ∧ Spent096.same 1 (done [rest]) (done []) ∧
    IsGreatest (portsOf (done [rest]) true) 6 ∧ IsGreatest (portsOf (done []) true) 2 ∧
    ∃ q : Bool, let u : W := .single (probe true (diagonal 6) q)
      InClass 2 gTwo source ⟨gTwo,(done [rest]).append u⟩ ∧
      ¬InClass 2 gTwo source ⟨gTwo,(done []).append u⟩ ∧
      (charge ((done [rest]).append u)).card=4 := by
  have x : IsGreatest (portsOf (done [rest]) true) 6 := (edges (Lone096.endAt [rest])).1
  have y : IsGreatest (portsOf (done []) true) 2 := (edges (Lone096.endAt [])).1
  obtain ⟨q,yes⟩ := x.1
  refine ⟨?_,(Balance046.zero _).mpr Balance046.nilVal,Balance046.threeSame _ _,x,y,q,yes,?_,?_⟩
  · rw [Balance046.zero,Balance046.head,Balance046.nilVal];rfl
  · intro no
    have e := y.2 (show 6 ∈ portsOf (done []) true from ⟨q,no⟩)
    omega
  · have fee := TwoRouteCounts096.probeFee [] true (diagonal 6) q
    rw [charge_append,(TwoRouteCounts096.supplied []).2] at fee
    rw [charge_append,(Lone096.endAt _).2]
    exact fee

theorem answer (f : Rule) (m : ℕ) (p : val (f up)=m)
    (q : val (f down)= -(m:ℤ)) (z : val (f rest)=0) (t : Tape) :
    val (act f t)=m*val t := by
  induction t with
  | nil => rw [show act f []=[] by rfl,Balance046.nilVal,mul_zero]
  | cons i t ih =>
    change val (f i++act f t)=_
    rw [together,ih,Balance046.head,mul_add]
    cases i
    · rw [p,show unit (cell up)=1 by decide +kernel,mul_one]
    · rw [q,show unit (cell down)= -1 by decide +kernel,mul_neg_one]
    · rw [z,show unit (cell rest)=0 by rfl,mul_zero]

theorem both (t : Tape) :
    val (act swallow t)=2*val t ∧ val (act double t)=2*val t := by
  constructor
  · exact answer swallow 2 (value _ _) (by rw [swallow,(opposite _).2,value]) Balance046.nilVal t
  · apply answer double 2
    all_goals simp only [double,Balance046.head,Balance046.nilVal];decide +kernel

theorem preserved (p q : Tape) :
    (blank (done (act swallow p++act swallow q)) ↔ blank (done (p++q))) ∧
    (blank (done (act double p++act double q)) ↔ blank (done (p++q))) := by
  rw [Compare046.pair,Compare046.pair,Compare046.pair,(both p).1,(both q).1,(both p).2,(both q).2]
  omega

theorem deletion : supplies (visits 2) (act swallow) ∧ same (swallow rest) [] ∧
    ¬RoundVoid096.check (visits 2) := by
  refine ⟨?_,(Local046.emptyTest _).mpr rfl,Separation046.actual.2.2⟩
  unfold supplies
  rw [Isolated046.sameRoom,LiveRounds096.each,LiveRounds096.number]
  change (stretch 8 2).length=8 ∧ val (stretch 8 2)=(2:ℤ)
  exact ⟨Balance046.length (by decide),value _ _⟩

/-- Doubling a short run also gives the two-round singleton. This
    comparison changes the incoming width. -/
theorem short :
    Spent096.same 2 (done (act double (stretch 4 1)))
      (finished (visits 2) SingleReturn096.single SingleReturn096.single) ∧
    ¬same (double rest) [] ∧ ¬supplies (visits 2) (act double) := by
  refine ⟨?_,?_,?_⟩
  · rw [Isolated046.sameRoom,(both _).2,value,LiveRounds096.each,LiveRounds096.number]
    exact ⟨rfl,rfl⟩
  · rw [Local046.emptyTest];simp [double]
  · unfold supplies
    rw [Isolated046.sameRoom,LiveRounds096.number]
    exact fun h => (by decide +kernel :
      (act double (stretch (4*2) 1)).length≠4*2) h.1

end Astra.Vacancy046
