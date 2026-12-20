/-
APF Foundation Ledger — private research, Seeker 225
name: APFSeeker_one_common_test_of_the_fresh_port_reads_the_relative_sign_on_the_actual_arrivals
title: The two fresh port guards read the sum and difference of the actual incoming terms
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, First224.
statement: The two fresh port guards read the sum and difference of the actual incoming terms. The choice of preparation is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_reference_and_the_reversed_input_route_the_whole_signal_to_opposite_ports
import Theorems.Thm_APFSeeker_a_flight_make_and_reread_of_one_column_has_exactly_one_address

set_option autoImplicit false

namespace Seeker.Relative225

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst madeFirstF)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (flight)
open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.First224 (cut early five)
open Seeker.Homes223 (full)

theorem inspect (s : Room) (a d : Bool) (f : s.1.2 = arrived a) (p : V3) :
    runs (mk p d) s ↔ TwoWays.firstOpen d (arrived a p remote) := by
  change (∃ q, TwoWays.firstOpen d (s.1.2 p q)) ↔ _
  rw [f]
  constructor
  · rintro ⟨q,h⟩
    by_cases e : q = remote
    · rwa [e] at h
    · rw [offColumn a q e p] at h
      cases d <;> simp [TwoWays.firstOpen,zeroJ] at h
  · exact fun h => ⟨remote,h⟩

theorem detect (s : Room) (a d : Bool) (f : s.1.2 = arrived a) :
    (∃ z, Executes step (offer d) s z) ↔ d = a := by
  rw [offer,read,inspect s a d f,ports]
  cases a <;> cases d <;> simp only [TwoWays.firstOpen] <;> decide

theorem rerecord (s : Room) (a d : Bool) (f : s.1.2 = arrived a) :
    (∃ z, Executes step (get site d) s z) ↔ d = a := by
  rw [read,inspect s a d f,returnPort]
  cases a <;> cases d <;> simp only [TwoWays.firstOpen] <;> decide

theorem readsSum (s : Room) (a : Bool) (f : s.1.2 = arrived a) :
    let x := four (input a) east remote
    ((∃ z, Executes step (offer true) s z) ↔ x.1.x + x.2.r ≠ 0) ∧
    ((∃ z, Executes step (offer false) s z) ↔ x.1.x - x.2.r ≠ 0) := by
  intro x
  rw [offer,offer,read,read,inspect s a true f,inspect s a false f]
  exact localCriterion a

theorem sample (s : Room) (a : Bool) (f : s.1.2 = arrived a) :
    Executes step (offer a) s (put (port a) a s) ∧
      (put (port a) a s).1.1 (addr (port a) a) = true := by
  have ex := (detect s a a f).mpr rfl
  exact ⟨run _ _ _ ((read _ _ _).mp ex),kept _ _ _⟩

end Seeker.Relative225
