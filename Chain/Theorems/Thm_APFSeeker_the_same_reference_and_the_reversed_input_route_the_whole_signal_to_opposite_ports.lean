/-
APF Foundation Ledger — private research, Seeker 225
name: APFSeeker_the_same_reference_and_the_reversed_input_route_the_whole_signal_to_opposite_ports
title: The same reference and the reversed signal combine on the fifth tick and exit at different ports
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, First224.
statement: The same reference and the reversed signal combine on the fifth tick and exit at different ports. The choice of preparation is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_sides_reload_the_same_nonzero_pair_at_home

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

theorem reference (a : Bool) :
    four (input a) east remote = j 0 (-32) (if a then -32 else 32) 0 := by
  cases a <;> decide +kernel

theorem signal (a : Bool) :
    let x := four (input a) east remote
    x.1.x = -32 ∧ x.2.r ^ 2 = 32 ^ 2 ∧
    (tickFirst 2 (four (input a)) ⟨1,0,2⟩ remote).1.x = x.1.x + x.2.r ∧
    (arrived a (port true) remote).1.x = x.1.x + x.2.r := by
  cases a <;> decide +kernel

theorem ports (a d : Bool) :
    arrived a (port d) remote =
      if a = d then (if d then j 0 (-64) 0 0 else j 0 0 64 0) else zeroJ := by
  cases a <;> cases d <;> decide +kernel

theorem returnPort (a : Bool) : arrived a site remote =
    if a then j 0 128 0 0 else j 0 0 (-128) 0 := by
  cases a <;> decide +kernel

theorem offColumn (a : Bool) : ∀ q, q ≠ remote → ∀ p, arrived a p q = zeroJ := sixColumn (column _ _)

theorem localCriterion (a : Bool) :
    let x := four (input a) east remote
    (TwoWays.firstOpen true (arrived a (port true) remote) ↔ x.1.x + x.2.r ≠ 0) ∧
    (TwoWays.firstOpen false (arrived a (port false) remote) ↔ x.1.x - x.2.r ≠ 0) := by
  intro x
  unfold x
  rw [reference,ports,ports]
  cases a <;> simp only [TwoWays.firstOpen] <;> decide

end Seeker.Relative225
