/-
name: APFVoid_At_one_fixed_port_the_second_heading_against_the_first_gives_the_sum_of_the_two_settings_and_at_four_units_in_all_five_questions_tell_the_five_totals_apart
title: At one fixed port the second heading against the first gives the sum of the two settings, and at four units in all five questions tell the five totals apart
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 036, two local sign controls on one 096 flight (Closet void/member-local-units-096), 23 December 2026, 13:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. table, nativeValue, sameLaps, unitAtPort: S less three i R is i times the total times R.
 2. compared, bright, oneAnswer, price, billed: each question refuses its own total and allows the other four.
 3. classes: two preparations agree in every paid word exactly when their totals agree.
note: The reference is measured, and its size goes with the total. It is of one prepared family. It gives neither of the two family laws that P10 asks. P10 is not derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ThePortAndItsTwoHeadingsAfterEachNumberOfLaps
import Theorems.Thm_APFVoid_On_096_each_bank_by_a_guard_of_its_own_adds_none_or_two_or_four_laps_to_one_flight_and_two_opposite_settings_have_every_paid_future_of_two_empty_ones
import Theorems.Thm_APFVoid_The_rule_of_the_flight_at_the_fixed_port_after_two_and_four_and_six_and_eight_and_ten_laps_worked_out_one_cell_at_a_time
import Definitions.Def_APFVoid_GuardsThatAskOneBankAndTheLapsThatTheyAdd

set_option autoImplicit false

noncomputable section

namespace Astra.LocalReceiver096

open APFPaper6 APFPaper6.TurnRule3 APFPaper1.Continuation APFOne

open TwoWaysGrid (JField zeroJ onlyAtJ gainPair)

open TwoWays (Joint2)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (W kept source state)

open UnitSeats096 (Seat val index)

open LocalFlights096 (chosen level)

open LocalKernel096 (atPort applyRows firstRows)

open TicksBeforePair (site)

theorem table (k : Fin 5) : LocalKernel096.basis (3*laps k) atPort=coeff k := by
  fin_cases k
  exact LocalTables096.at0
  exact LocalTables096.at1
  exact LocalTables096.at2
  exact LocalTables096.at3
  exact LocalTables096.at4

private theorem serviced : kept.1.2=onlyAtJ site site startCell := by
  exact (CornerScalar.localized Seeker.Derivation.zeroGain site site TwoWays.singlet).symm

private theorem originalField (n : Nat) : (state n).1.2 = RouteRim096.secondLap^[n] (onlyAtJ site site startCell) := by
  induction n with
  | zero => exact serviced
  | succ n ih => rw [Function.iterate_succ_apply']; exact congrArg RouteRim096.secondLap ih

theorem nativeValue (k : Fin 5) : (carrier k).1.2 site atPort=sample k := by
  rw [carrier,originalField,LocalKernel096.onDelta,table]; rfl

private theorem supported (n : Nat) (p : V3) (notHome : p≠site) :
    ∀ q,(state n).1.2 p q=zeroJ := by
  have tick {F : JField} (k : Fin 3) (h : ∀ q,F p q=zeroJ) : ∀ q,TwoWaysGrid.tickSecond k F p q=zeroJ := by
    intro q; simp [TwoWaysGrid.tickSecond,MarkGrid.tickField,MarkWorld.relay,h,zeroJ]
  induction n with
  | zero => intro q; rw [originalField]; simp [onlyAtJ,notHome]
  | succ n ih => exact tick 0 (tick 2 (tick 1 ih))

theorem sameLaps (a b : Seat) : level a b=laps (index a b) := by
  simp [level,LocalFlights096.duration,laps,index]; omega

theorem unitAtPort (a b : Seat) :
    let x := (state (level a b)).1.2 site atPort
    res x ≠ 0 ∧ sig x - imag 3 * res x = imag (val a + val b)*res x := by
  dsimp only
  have h : (state (level a b)).1.2 site atPort = sample (index a b) := by
    rw [sameLaps]; exact nativeValue _
  rw [h]
  fin_cases a <;> fin_cases b <;> decide +kernel

private theorem trialRaw (n : Nat) (s : Room) :
    ((TwoRouteCounts096.advance true)^[n] s).1.2 = RouteRim096.firstLap^[n] s.1.2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply']; exact congrArg RouteRim096.firstLap ih

theorem compared (j k : Fin 5) :
    (((TwoRouteCounts096.advance true)^[laps j] (carrier k)).1.2) atPort atPort =
      firstRows (coeff j) (sample k) := by
  rw [trialRaw,LocalKernel096.firstOnSlice _ _ _ (sample k),table]
  intro p; by_cases e : p=site
  · subst p; simp [nativeValue]
  · simpa [e,carrier] using supported (laps k) p e atPort

theorem bright (j k : Fin 5) : runs gate ((TwoRouteCounts096.advance true)^[laps j] (carrier k)) ↔ k≠j := by
  change gainPair true ((((TwoRouteCounts096.advance true)^[laps j] (carrier k)).1.2) atPort atPort) ≠ zeroJ ↔ k≠j
  rw [compared]
  fin_cases j <;> fin_cases k <;> decide +kernel

theorem oneAnswer (j k : Fin 5) : (∃ y,Executes step (ask j) (carrier k) y) ↔ k≠j := by
  have pre := (UnitTests096.fly (laps j) (carrier k)).1
  constructor
  · rintro ⟨_,go⟩
    obtain ⟨s,pr,_,⟨yes,_⟩,_⟩ := (executes_append step _ _ _ _).mp go
    rw [(Seeker.Pair083.reached83 _ pr).symm.trans (Seeker.Pair083.reached83 _ pre)] at yes
    exact (bright _ _).mp yes
  · intro yes; exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,pre,_,⟨(bright _ _).mpr yes,rfl⟩,rfl⟩⟩

theorem price (j : Fin 5) : (keys ∪ charge (ask j)).card=4 := by
  rw [ask,charge_append,(UnitTests096.fly _ kept).2,Finset.empty_union,
    show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  decide +kernel

theorem billed (a b : Seat) (j : Fin 5) (C : NNReal) :
    InClass C gTwo source ⟨_,(chosen a b).append (ask j)⟩ ↔ index a b≠j ∧ 4≤cap C gTwo := by
  rw [LocalFlights096.future,sameLaps,price]
  change ((∃ y,Executes step (ask j) (carrier _ ) y) ∧ _) ↔ _
  rw [oneAnswer]; rfl

theorem classes (a b c d : Seat) (C : NNReal) (ok : 4 ≤ cap C gTwo) :
    (∀ {g : Ctx} (u : Word Fr gTwo g),
      InClass C gTwo source ⟨_,(chosen a b).append u⟩ ↔ InClass C gTwo source ⟨_,(chosen c d).append u⟩) ↔
      val a+val b=val c+val d := by
  constructor
  · intro h
    have read := h (ask (index c d))
    rw [billed,billed] at read
    have same : index a b=index c d := by by_contra ne; exact (read.mp ⟨ne,ok⟩).1 rfl
    have n := congrArg Fin.val same
    simp [index,val] at *; omega
  · intro same g w; exact LocalFlights096.cancel _ _ _ _ same w C

end Astra.LocalReceiver096
