/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_no_aligned_native_word_reproduces_all_real_momentum_reports_of_the_first_live_sparse_knock
title: No aligned original replacement can match all real momentum reports of the first sparse contact at one nonzero gain
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: No aligned original replacement can match all real momentum reports of the first sparse contact at one nonzero gain. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_real_momentum_readings_determine_the_values_of_each_finite_packet
import Definitions.Def_APFSeeker_TheFirstTravelingRowAtTheFirstSparseEncounter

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

theorem finiteRow {F : JField} (b : finiteBox F) :
    bounded (fun q => (see F site q).1) := by
  obtain ⟨S,h⟩ := b
  exact ⟨S,fun q n => by simp [see,h site q (Or.inr n),zeroJ,toC]⟩

theorem sparseBound (L : ℕ) : bounded (sparse L) :=
  finiteRow (placed (cube L) _ (afterService _ (Orbit101.lapRun101 2 served))).1

theorem mainHand {F G : Packet} {d : ℂ} {l r : Hand → Hand}
    (e : matchesAll F G d l r) : ∀ p, reading (kC 1 p) F = d • reading (kC 1 p) G := by
  intro p
  exact Prod.ext (congrFun (e p) (Sum.inl 0)) (congrFun (e p) (Sum.inl 1))

theorem mismatch {g : Ctx} {y : St g} (k : g.1.2 = 0)
    (s : Seeded g.1.2 y.1.2) (b : native y.1.2)
    {L : ℕ} (h : 3 ≤ L) {d : ℂ} (n : d ≠ 0) (l r : Hand → Hand) :
    ¬ matchesAll (sampleRow y) (sparse L) d l r := by
  intro e
  rw [k] at s
  have f : bounded (sampleRow y) := finiteRow b.1
  exact noFirst n h s (determine f (sparseBound L) d (mainHand e))

theorem noCommonWord {g : Ctx} {y : St g} (k : g.1.2 = 0)
    (w : Word Fr gTwo g) (e : Executes step w served y)
    {L : ℕ} (h : 3 ≤ L) {d : ℂ} (n : d ≠ 0) (l r : Hand → Hand) :
    ¬ matchesAll (sampleRow y) (sparse L) d l r :=
  mismatch k (anyRun w e base) (afterService w e) h n l r

theorem noCommonAfter {g : Ctx} {y : St g} (k : g.1.2 = 0)
    (a j : ℕ) (w : Word Fr gTwo g) (e : Executes step w (room a j) y)
    {L : ℕ} (h : 3 ≤ L) {d : ℂ} (n : d ≠ 0) (l r : Hand → Hand) :
    ¬ matchesAll (sampleRow y) (sparse L) d l r := by
  have f : native (room a j).1.2 := by
    rw [sameGrid]
    exact afterService _ (Orbit101.lapRun101 j served)
  intro z
  have b : bounded (sampleRow y) := finiteRow (follow w e f).1
  exact timedRow a j k w e h n (determine b (sparseBound L) d (mainHand z))

end

end Seeker.Mark216
