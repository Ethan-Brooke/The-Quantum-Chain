/-
name: APFVoid_If_the_three_settings_of_one_seat_can_be_told_apart_the_two_checks_have_opposite_senses_and_the_empty_wait_is_midway_so_equal_totals_at_one_width_have_all_futures_alike
title: If the three settings of one seat can be told apart, the two checks have opposite senses and the empty wait is midway, so equal totals at one width have all futures alike
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 037, signed multiplicity from two gate checks (Closet void/rail-families-096), 23 December 2026, 14:08. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. sameIff, distinguishIff, forced: no rule of adding or cancelling is used.
 2. allTests, cancelEverywhere, fastest: the total is all that is kept at one width.
 3. timing, native, memberBill, terminal: the quickest such choice is that of the study before.
 4. acrossWidths, loseWidth, noDeletion: the width is not kept, and a row of an opposite pair may not be struck out.
note: The menu of two waits is supplied. It is of one prepared family. It gives neither of the two family laws that P10 asks. P10 is not derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_SettingsToldApartByPaidWords
import Theorems.Thm_APFVoid_With_two_gate_checks_for_each_bank_and_one_common_choice_of_two_waits_just_one_branch_of_each_check_runs_and_a_row_is_a_wait_fixed_by_its_settings
import Theorems.Thm_APFVoid_If_the_delay_of_an_empty_seat_is_midway_between_those_of_the_two_signs_lists_of_one_width_and_one_total_have_the_same_paid_futures_and_reversal_keeps_this_only_then
import Theorems.Thm_APFVoid_The_port_opens_again_after_two_laps_and_no_sooner_none_and_two_and_four_are_the_quickest_delays_in_order_and_another_order_can_tell_an_opposite_pair_from_two_empty_seats
import Definitions.Def_APFVoid_TwoChecksForEachBankWithTwoWaitsInCommon
import Definitions.Def_APFVoid_TheSignedTotalOfAListAndItsReversal
import Definitions.Def_APFVoid_WhenThePortOpensAndARivalOrderOfDelays

set_option autoImplicit false

noncomputable section

namespace Astra.RailLaw096

open APFPaper1.Continuation APFOne

open FamilyFlight096 (Clock Row Plan elapsed agrees)

open FamilyRule096 (total balanced)

open RailPulse096 (Drive clock run transfer)

open UnitSeats096 (Seat)

open LocalFlights096 (duration)

open EmissionMultiplicity (source)

open FamilyPort096 (serves byLap)

theorem sameIff (C : NNReal) (d : Drive) (l r : Plan) :
    same C d l r ↔ agrees C (clock d) l r := by
  constructor
  · intro h g w; rw [← transfer,← transfer]; exact h w
  · intro h g w; rw [transfer,transfer]; exact h w

theorem distinguishIff (C : NNReal) (ok : 4 ≤ cap C gTwo) (d : Drive) :
    distinguishes C d ↔ Function.Injective (clock d) := by
  have eq (a b : Seat) : same C d [(a,1)] [(b,1)] ↔ clock d a=clock d b := by
    rw [sameIff,FamilyFlight096.classified C ok]
    simp [elapsed,FamilyFlight096.delay]
  exact ⟨fun h a b e => h a b ((eq a b).mpr e),fun h a b e => h ((eq a b).mp e)⟩

/-- The gate polarity and length of either alternative are arbitrary. -/
theorem forced (d : Drive) (inj : Function.Injective (clock d)) : balanced (clock d) := by
  have a := inj.ne (show (0:Seat)≠1 by decide)
  have b := inj.ne (show (1:Seat)≠2 by decide)
  have c := inj.ne (show (0:Seat)≠2 by decide)
  have neg : clock d 0=d.wait (d.gate false true)+d.wait (d.gate true false) := rfl
  have nil : clock d 1=d.wait (d.gate false false)+d.wait (d.gate true false) := rfl
  have pos : clock d 2=d.wait (d.gate false false)+d.wait (d.gate true true) := rfl
  unfold balanced
  simp only [neg,nil,pos] at a b c ⊢
  cases u : d.gate false true <;> cases v : d.gate false false <;>
    cases w : d.gate true true <;> cases x : d.gate true false <;>
    simp only [u,v,w,x] at a b c <;> omega

theorem allTests (C : NNReal) (ok : 4 ≤ cap C gTwo) (d : Drive) (h : distinguishes C d)
    (l r : Plan) (width : l.length=r.length) :
    same C d l r ↔ total l=total r := by
  have inj := (distinguishIff C ok d).mp h
  rw [sameIff]
  exact FamilyRule096.counted C ok _ (forced d inj) (inj.ne (by decide)) l r width

theorem cancelEverywhere (C : NNReal) (d : Drive) (inj : Function.Injective (clock d))
    (l r : Plan) (w : l.length=r.length) (e : total l=total r) : same C d l r :=
  (sameIff C d l r).mpr (FamilyRule096.full C _ (forced d inj) l r w e)

theorem fastest (C : NNReal) (ok : 4 ≤ cap C gTwo) (d : Drive) (h : distinguishes C d)
    (live : serves (clock d)) (orient : clock d 0 < clock d 2) :
    10 ≤ 2+clock d 2+clock d 2 ∧ (byLap (clock d) 10 ↔ clock d=duration) := by
  have z := forced d ((distinguishIff C ok d).mp h)
  unfold balanced at z
  exact FamilyPort096.bound _ live (by omega)

theorem timing : clock direct=duration := by
  funext s; fin_cases s <;> rfl

theorem native (C : NNReal) (a b : Seat) {g : Ctx} (w : Word Fr gTwo g) :
    InClass C gTwo source ⟨g,(run direct [(a,b)]).append w⟩ ↔
    InClass C gTwo source ⟨g,(LocalFlights096.chosen a b).append w⟩ := by
  rw [transfer,timing]; exact FamilyPort096.original C a b w

theorem memberBill (C : NNReal) (d : Drive) (l : Plan) :
    InClass C gTwo source ⟨_,run d l⟩ ↔ 3≤cap C gTwo := by
  have size : (OccupiedFlight.charge (run d l)).card=3 := by
    rw [(RailPulse096.supplied _ _).2,← (TwoRouteCounts096.supplied []).2]
    exact TwoRouteCounts096.prefixCost _
  change (_ ∧ ((OccupiedFlight.charge _).card:NNReal) ≤ _) ↔ _
  rw [size]
  exact ⟨And.right,fun h => ⟨⟨_,(RailPulse096.supplied _ _).1⟩,h⟩⟩

theorem terminal (C : NNReal) (a b : Seat) (j : Fin 5) :
    (InClass C gTwo source ⟨_,(run direct [(a,b)]).append (LocalReceiver096.ask j)⟩ ↔
      UnitSeats096.index a b≠j ∧ 4≤cap C gTwo) ∧
    (InClass C gTwo source ⟨_,(run direct [(a,b)]).append LocalDeliver096.handoff⟩ ↔
      5≤cap C gTwo) := by
  rw [native,native,LocalReceiver096.billed,LocalDeliver096.wholeBill]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem acrossWidths (C : NNReal) (ok : 4≤cap C gTwo) (l r : Plan) :
    same C direct l r ↔ 2*(l.length:ℤ)+total l=2*(r.length:ℤ)+total r := by
  rw [sameIff,timing,FamilyFlight096.classified C ok]
  have e (p : Plan) : (elapsed duration p:ℤ) = 4*(p.length:ℤ)+2*total p := by
    rw [FamilyRule096.linear _ (by decide +kernel)]
    rw [show FamilyRule096.spacing duration=2 from rfl,show duration 1=2 from rfl]
    push_cast
    ring
  have left := e l
  have right := e r
  omega

theorem loseWidth (C : NNReal) (ok : 4 ≤ cap C gTwo) :
    same C direct [(0,0)] [] ∧ ¬same C direct [(0,2)] [] ∧
    same C direct [(0,2)] [(1,1)] := by
  rw [acrossWidths C ok,acrossWidths C ok,acrossWidths C ok]; decide +kernel

/-- For a pure forward flight, literal deletion of the two slots would
    already make both held signs contribute zero time. -/
theorem noDeletion (C : NNReal) (ok : 4 ≤ cap C gTwo) (f : Clock)
    (h : agrees C f [(0,2)] []) : f 0=0 ∧ f 2=0 := by
  rw [FamilyFlight096.classified C ok] at h
  simpa [elapsed,FamilyFlight096.delay] using h

end Astra.RailLaw096
