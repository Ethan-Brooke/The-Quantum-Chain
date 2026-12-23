/-
name: APFVoid_The_port_opens_again_after_two_laps_and_no_sooner_none_and_two_and_four_are_the_quickest_delays_in_order_and_another_order_can_tell_an_opposite_pair_from_two_empty_seats
title: The port opens again after two laps and no sooner, none and two and four are the quickest delays in order, and another order can tell an opposite pair from two empty seats
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 037, signed multiplicity from two gate checks (Closet void/rail-families-096), 23 December 2026, 14:08. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. original, parity, even, atFive, firstRepeat: when the port opens.
 2. working, bound: ten laps at the longest.
 3. rivalTrial, rivalBill, rivalBreak: the same port, the same longest time and the same bills, and yet an opposite pair is seen.
note: So the port, the time and the price do not choose the midway delay by themselves. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_WhenThePortOpensAndARivalOrderOfDelays
import Theorems.Thm_APFVoid_On_096_any_list_of_settings_loaded_one_row_after_another_on_one_flight_is_prepared_for_three_units_and_two_lists_have_the_same_paid_futures_exactly_when_their_laps_agree
import Definitions.Def_APFVoid_RowsOfTwoSettingsLoadedOnOneFlight

set_option autoImplicit false

noncomputable section

namespace Astra.FamilyPort096

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open TicksBeforePair (site)

open TwoWaysGrid (zeroJ)

open LocalKernel096 (atPort)

open UnitSeats096 (Seat)

open FamilyFlight096

open LocalFlights096 (duration chosen)

open EmissionMultiplicity (state source W)

open OccupiedFlight (charge)

open Seeker.Dispatch (keys)

theorem original (C : NNReal) (a b : Seat) {g : Ctx} (w : Word Fr gTwo g) :
    InClass C gTwo source ⟨g,(word duration [(a,b)]).append w⟩ ↔
    InClass C gTwo source ⟨g,(chosen a b).append w⟩ := by
  rw [future,LocalFlights096.future]
  simp only [elapsed,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    delay,LocalFlights096.level,Nat.add_assoc]

private theorem tick (k : Fin 3) (n : ℕ) (F : TwoWaysGrid.JField) (h : support n F) :
    support (if k=0 then n+1 else n) (TwoWaysGrid.tickSecond k F) := by
  intro p q e
  have lo : (MarkGrid.behind k q).x % 2 ≠ (n:ℤ) % 2 := by
    fin_cases k <;> simp [MarkGrid.behind] at e ⊢ <;> omega
  have hi : (MarkGrid.ahead k q).x % 2 ≠ (n:ℤ) % 2 := by
    fin_cases k <;> simp [MarkGrid.ahead] at e ⊢ <;> omega
  simp [TwoWaysGrid.tickSecond,MarkGrid.tickField,MarkWorld.relay,h p _ lo,h p _ hi,zeroJ]

theorem parity (n : ℕ) : support n (state n).1.2 := by
  induction n with
  | zero =>
    intro p q e
    have diff : q≠site := by rintro rfl; exact e rfl
    change CornerScalar.field _ (TwoWaysGrid.onlyAtJ site site TwoWays.singlet) p q = zeroJ
    simp [CornerScalar.field,TwoWaysGrid.onlyAtJ,diff,CornerScalar.joint,CornerScalar.num,
          TwoWays.cmul,zeroJ]
  | succ n ih =>
    exact tick 0 n _ (tick 2 n _ (tick 1 n _ ih))

theorem even (n : ℕ) (h : reaches n) : n%2=0 := by
  obtain ⟨p,yes⟩ := h
  change TwoWays.secondOpen true ((state n).1.2 p atPort) at yes
  by_contra bad
  have e : atPort.x%2≠(n:ℤ)%2 := by simp [atPort]; omega
  rw [parity n p atPort e] at yes
  simp [TwoWays.secondOpen,MarkWorld.SideOpen,zeroJ] at yes

theorem atFive (k : Fin 5) : reaches (LocalReceiver096.laps k) := by
  obtain ⟨_,⟨_,⟨yes,_⟩,_⟩,_⟩ := (executes_append step _ _ _ _).mp (LocalDeliver096.execution k)
  exact yes

/-- First positive delay for which one bank can change the flight while the same port opens. -/
theorem firstRepeat :
    reaches 2 ∧ reaches (2+2) ∧ ∀ n : ℕ, 0<n → reaches (2+n) → 2≤n := by
  refine ⟨atFive 0,atFive 1,?_⟩
  intro n pos h
  have e := even _ h
  omega

theorem working : serves duration ∧ byLap duration 10 := by
  constructor
  · intro a b
    change reaches (LocalFlights096.level a b)
    rw [LocalReceiver096.sameLaps]; exact atFive _
  · intro a b; unfold duration; omega

theorem bound (f : Clock) (live : serves f) (order : f 0 < f 1 ∧ f 1 < f 2) :
    10 ≤ 2+f 2+f 2 ∧ (byLap f 10 ↔ f=duration) := by
  have h := even _ (live 0 1)
  have k := even _ (live 1 2)
  refine ⟨by omega,?_,?_⟩
  · intro fast
    have t := fast 2 2
    funext a
    fin_cases a <;> simp [duration] <;> omega
  · rintro rfl; exact working.2

theorem rivalTrial (C : NNReal) (a b : Seat) {g : Ctx} (w : Word Fr gTwo g) :
    InClass C gTwo source ⟨g,(word rival [(a,b)]).append w⟩ ↔
    InClass C gTwo source ⟨g,(chosen (swapVacant a) (swapVacant b)).append w⟩ := by
  rw [future,LocalFlights096.future]
  simp only [elapsed,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    delay,rival,LocalFlights096.level,Nat.add_assoc]

theorem rivalBill (C : NNReal) (a b : Seat) (j : Fin 5) :
    (InClass C gTwo source ⟨_,(word rival [(a,b)]).append (LocalReceiver096.ask j)⟩ ↔
       UnitSeats096.index (swapVacant a) (swapVacant b) ≠ j ∧ 4≤cap C gTwo) ∧
    (InClass C gTwo source ⟨_,(word rival [(a,b)]).append LocalDeliver096.handoff⟩ ↔
       5≤cap C gTwo) := by
  rw [rivalTrial,rivalTrial,LocalReceiver096.billed,LocalDeliver096.wholeBill]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem rivalBreak (C : NNReal) (ok : 4 ≤ cap C gTwo) :
    serves rival ∧ byLap rival 10 ∧
    InClass C gTwo source ⟨_,(word rival [(0,2)]).append (LocalReceiver096.ask 4)⟩ ∧
    ¬InClass C gTwo source ⟨_,(word rival [(1,1)]).append (LocalReceiver096.ask 4)⟩ := by
  refine ⟨fun a b => working.1 (swapVacant a) (swapVacant b),
    fun a b => working.2 (swapVacant a) (swapVacant b),?_,?_⟩
  · exact (rivalBill C 0 2 4).1.mpr ⟨by decide,ok⟩
  · intro h; exact ((rivalBill C 1 1 4).1.mp h).1 rfl

end Astra.FamilyPort096
