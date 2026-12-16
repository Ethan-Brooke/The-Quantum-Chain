/-
APF Foundation Ledger — private research, Seeker 218
name: APFSeeker_no_link_table_can_match_the_full_momentum_family_after_this_opposed_writer_and_six_ticks
title: For an arbitrary opposed writer input the entire family of real momentum reports cannot agree up to nonzero scale
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 217 and Sib 523.
statement: For an arbitrary opposed writer input the entire family of real momentum reports cannot agree up to nonzero scale. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_link_table_leaves_at_least_eight_times_the_written_row_weight_at_four_outputs
import Theorems.Thm_APFSeeker_the_four_components_are_zero_on_the_literal_exchange_at_every_allowed_spacing

import Theorems.Thm_APFSeeker_the_linked_and_plain_fields_are_both_supported_on_the_twenty_seven_even_positions

set_option autoImplicit false

namespace Seeker.Next218
open Seeker.Link217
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
open Seeker.Mark216
open APFOne.Quarter (LinksQ StQ actQO runsQO stepQO InClassQO)
open APFOne.TurnWriter (writer writeServe)
open APFPaper6.TwoWaysGrid (onlyAtJ gainPair)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFSib.Links (tickSecondThrough tickThrough trueFrom iPow iTurn)
open Seeker.Coupling (put cutQ twiceQ passage trial motion)
open Seeker.Derivation (flat flatFinish flatWrite sameWord)
open Seeker.Pair083 (named83)
open Seeker.Return (satisfies)
noncomputable section

open APFOne.TurnWriter (pairKey)

theorem fieldFinite (L : LinksQ) (J : Joint2) : bounded (fun q => toC (rowOut L J q)) := by
  let S : Finset ℤ := {-2,0,2}
  let v : ℤ × ℤ × ℤ → V3 := fun p => ⟨p.1,p.2.1,p.2.2⟩
  refine ⟨(S ×ˢ S ×ˢ S).image v,?_⟩
  intro q nq
  have eq : twiceQ L (onlyAtJ site site J) site q = zeroJ := by
    by_contra neg
    obtain ⟨x,y,z⟩ := box L J q neg
    apply nq
    apply Finset.mem_image.mpr
    exact ⟨(q.x,q.y,q.z),by simpa [S] using And.intro x (And.intro y z),rfl⟩
  simp [rowOut,eq,zeroJ,toC]

theorem noRow {n : ℕ} (h : 3 ≤ n) (L : LinksQ) (J : Joint2)
    (hj : north J.1 = 0) {d : ℂ} (nd : d ≠ 0) :
    ¬ ∀ q, toC (rowOut L J q) = d • sparse n q := by
  intro e
  have b := bound L J hj
  rw [vanishes h _ d e] at b
  have j : J.1 = zeroJ.1 := by
    unfold sizeN north south at b
    have z (r : ℤ) (k : r = J.1.r ∨ r = J.1.x ∨ r = J.1.y ∨ r = J.1.z) : r = 0 := by
      rcases k with rfl|rfl|rfl|rfl <;> nlinarith
    have t := And.intro (z _ (.inl rfl)) (And.intro (z _ (.inr (.inl rfl)))
      (And.intro (z _ (.inr (.inr (.inl rfl)))) (z _ (.inr (.inr (.inr rfl))))))
    cases J with
    | mk x y =>
      cases x
      simpa [zeroJ] using t
  have nil : ∀ p, (onlyAtJ site site J site p).1 = zeroJ.1 := by
    intro p
    unfold onlyAtJ
    split
    · exact j
    rfl
  have tick {F : Field} (k : Fin 3) (t : ∀ p, F p = zeroJ.1) : ∀ p, pick k L F p = zeroJ.1 :=
    fun p => zeroStep L (t _) (t _)
  have v : rowOut L J site = zeroJ.1 :=
    tick 0 (tick 2 (tick 1 (tick 0 (tick 2 (tick 1 nil))))) site
  have a := e site
  rw [v,show sparse n site = (-16*I,0) from congrArg Prod.fst (hit n)] at a
  have u := congrArg Prod.fst a
  norm_num [zeroJ,toC,nd] at u

theorem noAll {n : ℕ} (h : 3 ≤ n) (L : LinksQ) (A : Joint2)
    {d : ℂ} (nd : d ≠ 0) (l r : Hand → Hand) :
    ¬ matchesAll (fun q => toC (rowOut L (gainPair false A) q)) (sparse n) d l r :=
  fun m => noRow h L (gainPair false A) rfl nd
    (determine (fieldFinite L _) (sparseBound n) d (mainHand m))

end

end Seeker.Next218
