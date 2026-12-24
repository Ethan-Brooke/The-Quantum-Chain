/-
name: APFVoid_The_edge_of_the_flight_gives_the_sum_against_a_fixed_four_the_preparation_costs_three_units_and_with_no_wait_for_empty_seats_opposite_pairs_match_them_only_if_none_waits
title: The edge of the flight gives the sum against a fixed four, the preparation costs three units, and with no wait for empty seats opposite pairs match them only if none waits
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 036, two local sign controls on one 096 flight (Closet void/member-local-units-096), 23 December 2026, 13:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. outer, literalMeter: the sum, with nothing divided out.
 2. preparationBill: three units.
 3. zeroWait: for flights that only go forward.
note: It is of one prepared family. It gives neither of the two family laws that P10 asks. P10 is not derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheEdgeOfTheFlightAfterSomeLaps
import Theorems.Thm_APFVoid_On_096_each_bank_by_a_guard_of_its_own_adds_none_or_two_or_four_laps_to_one_flight_and_two_opposite_settings_have_every_paid_future_of_two_empty_ones
import Definitions.Def_APFVoid_GuardsThatAskOneBankAndTheLapsThatTheyAdd

set_option autoImplicit false

noncomputable section

namespace Astra.LocalRim096

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open TicksBeforePair (site)

open OccupiedFlight (charge)

open EmissionMultiplicity (W state source kept front point ways imbalance)

open UnitSeats096 (Seat val)

open LocalFlights096 (level chosen)

theorem outer (n : Nat) : edge (n+1) 0 = 4 := by
  have neg (t : Nat) (k : ℤ) (bad : k<0) : ways t k=0 := by
    induction t generalizing k with
    | zero => simp [ways,ne_of_lt bad]
    | succ t ih => rw [ways,ih k bad,ih (k-1) (by omega)]
  have first (t : Nat) : ways t 0=1 := by
    induction t with
    | zero => rfl
    | succ t ih => rw [ways,ih,neg _ _ (by decide)]
  rw [edge,EmissionMultiplicity.physicalCount]
  simp [imbalance,first,neg n (-1) (by decide)]

theorem literalMeter (a b : Seat) :
    edge (level a b) 0 = 4 ∧ edge (level a b) 1 - 4*Complex.I*edge (level a b) 0 =
      8*Complex.I*((val a : ℂ)+(val b : ℂ)) := by
  let n := 1+LocalFlights096.duration a+LocalFlights096.duration b
  have h : level a b=n+1 := by unfold level n; omega
  rw [h,outer]
  refine ⟨rfl,?_⟩
  rw [edge,EmissionMultiplicity.unitsAtOneBackward]
  simp [n,LocalFlights096.duration,val]; ring

theorem preparationBill (a b : Seat) (C : NNReal) :
    InClass C gTwo source ⟨_,chosen a b⟩ ↔ 3≤cap C gTwo := by
  have size : (charge (chosen a b)).card = 3 := by
    rw [chosen,LocalFlights096.chargePair,show Seeker.Dispatch.keys = resource gTwo (pKeepTwo site).val from rfl,
      ServingMotion.original_records]; decide +kernel
  change ((∃ _,_) ∧ ((charge (chosen a b)).card:NNReal) ≤ _) ↔ _
  rw [size]
  have ex := (LocalFlights096.runs a b a b _).mpr ⟨rfl,rfl,rfl⟩
  exact ⟨And.right,fun price => ⟨⟨_,ex⟩,price⟩⟩

private theorem numbers (n : Nat) :
    TwoRouteCounts096.bCount (List.replicate n false) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,TwoRouteCounts096.bCount,ih]

/-- If absence takes literally zero laps in both slots, equivalence to omission
of both opposite orders forces every member's forward-only delay to be zero. -/
theorem zeroWait (f g : Seat → Nat) (x y : Nat) (hf : f 1=0) (hg : g 1=0)
    (C : NNReal) (budget : 4 ≤ cap C gTwo)
    (first : TwoRouteCounts096.same C (List.replicate (x+f 0+g 2+y) false)
      (List.replicate (x+f 1+g 1+y) false))
    (second : TwoRouteCounts096.same C (List.replicate (x+f 2+g 0+y) false)
      (List.replicate (x+f 1+g 1+y) false)) :
    f 0=0 ∧ f 2=0 ∧ g 0=0 ∧ g 2=0 := by
  have l := ((TwoRouteCounts096.counted C budget _ _).mp first).2
  have r := ((TwoRouteCounts096.counted C budget _ _).mp second).2
  simp only [numbers,hf,hg,Nat.add_zero] at l r
  omega

end Astra.LocalRim096
