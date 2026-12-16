/-
APF Foundation Ledger — private research, Seeker 213
name: APFSeeker_TheJointFieldOnTheUninterruptedFlightAndItsTwoSeparatedEnds
title: The complete joint field at aligned cuts, both extreme readings, and their height separation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Builder 757 and 760, Sib 510, Seeker 209 and 212.
statement: The complete joint field at aligned cuts, both extreme readings, and their height separation. All physical claims concern the given original service and the specified field reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_original_flight_has_finite_support_and_an_exact_count_parity

set_option autoImplicit false

namespace Seeker.Hands213
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.MarkGrid (ahead behind)
open APFOne.TicksBeforePair (site)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open Seeker.Trial150 (launch Complete)
open Seeker.Orbit101 (room101 laps101)
open Seeker.Coupling (height)
open Seeker.Relay212
open APFSib.MirrorNode
open Complex Matrix
noncomputable section

def flight (n : ℕ) : Wave := see (room101 n served).1.2

def ends (n : ℕ) (X : Wave) : Prop :=
  ∃ (u v : V3) (r s : ℂ), height u = 3*((n:ℤ)+1) ∧ height v = -(3*((n:ℤ)+1)) ∧
    high X u ∧ low X v ∧ X site u = ((4,0),(4*I,0)) ∧
    X site v = ((0,r),(0,s)) ∧ r ≠ 0

def wide (d : ℤ) (X : Wave) : Prop :=
  ∃ u v, height v + d ≤ height u ∧ (X site u).1 ≠ 0 ∧ (X site v).1 ≠ 0
end

end Seeker.Hands213
