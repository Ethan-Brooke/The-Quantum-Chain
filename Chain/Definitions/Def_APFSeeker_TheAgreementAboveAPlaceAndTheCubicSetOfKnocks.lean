/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_TheAgreementAboveAPlaceAndTheCubicSetOfKnocks
title: Two traveling fields compared above one site and the integral lattice of holding sites
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: Two traveling fields compared above one site and the integral lattice of holding sites. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_signed_knock_at_any_set_of_places_preserves_the_position_phase_rule

set_option autoImplicit false

namespace Seeker.Mark216
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond)
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete home)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Prepare150 (atPhase reached knocks nextPhase)
open Seeker.Lineage091 (move91 flightWord91)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open Seeker.Return215 APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

def above (p : V3) (X Y : Wave) : Prop :=
  ∀ v : V3, Coupling.height p ≤ Coupling.height v → v ≠ p → X site v = Y site v

def cube (L : ℕ) (p : V3) : Bool :=
  decide ((L:ℤ) ∣ p.x ∧ (L:ℤ) ∣ p.y ∧ (L:ℤ) ∣ p.z)

def smallBox (n : ℕ) (p : V3) : Prop :=
  -(n:ℤ) ≤ p.x ∧ p.x ≤ n ∧ -(n:ℤ) ≤ p.y ∧ p.y ≤ n ∧ -(n:ℤ) ≤ p.z ∧ p.z ≤ n

end

end Seeker.Mark216
