/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_the_first_nonempty_sparse_knock_subtracts_one_home_term_from_every_momentum_report
title: The sparse target adds the same exact home correction to both momentum readings at the original moving sample
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: The sparse target adds the same exact home correction to both momentum readings at the original moving sample. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheSpectralWeightOfOneTravelingRow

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

theorem changeAtHome {L : ℕ} (h : 3 ≤ L) (p : V3) :
    sparse L p = actual true 2 p + Relay212.start (-16*I,16) p := by
  change (see _ site p).1 = (flight 2 site p).1 + _
  by_cases e : p = site
  · subst p
    rw [hit,homeTwo]
    simp [Relay212.start]
  rw [cubeOff h (by decide) p e]
  simp [Relay212.start,e]

theorem correction {L : ℕ} (h : 3 ≤ L) (a : Momentum) :
    reading a (sparse L) = reading a (actual true 2) + (-16*I,16) := by
  have bound : bounded (Relay212.start (-16*I,16)) :=
    ⟨{site},fun p n => by simp [Relay212.start,show p ≠ site by simpa using n]⟩
  obtain ⟨x,y⟩ := sums a _ (actualSpace true 2).1
  have t := sums a _ bound
  rw [pointRead] at t
  apply Prod.ext
  · apply (sums a _ (sparseBound L)).1.unique
    apply (x.add t.1).congr_fun
    intro p
    simp [changeAtHome h,mul_add]
  · apply (sums a _ (sparseBound L)).2.unique
    apply (y.add t.2).congr_fun
    intro p
    simp [changeAtHome h,mul_add]

theorem movingPair {L : ℕ} (h : 3 ≤ L) :
    reading mode (sparse L) = (16 * I * (Real.sqrt 3:ℂ) - 16*I,0) ∧
    reading (shifted mode) (sparse L) = (-16 * I * (Real.sqrt 3:ℂ) - 16*I,0) := by
  have x : (reading mode (actual true 2)).1 = _ := topTwo.1
  have y : (reading mode (actual true 2)).2 = _ := atTwo.1
  have u : (reading (shifted mode) (actual true 2)).1 = _ := topTwo.2
  have v : (reading (shifted mode) (actual true 2)).2 = _ := atTwo.2
  rw [correction h,correction h]
  constructor <;> apply Prod.ext <;> simp [x,y,u,v,sub_eq_add_neg]

end

end Seeker.Mark216
