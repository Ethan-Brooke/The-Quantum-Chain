/-
APF Foundation Ledger — private research, Seeker 210
name: APFSeeker_one_new_address_tests_the_same_side_at_home_or_the_missing_side_at_the_corner
title: One fresh native making exposes the exchange at home or just after the three free ticks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209. Original APFOne fragment semantics.
statement: One fresh native making exposes the exchange at home or just after the three free ticks. Scope is the original spent union on the indicated rooms and the separately priced tests.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_fresh_test_is_necessary_and_sufficient_to_break_a_three_key_comparison

set_option autoImplicit false
namespace Seeker.Profile210
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madePairF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.CornerScalar (field joint num)
open APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
noncomputable section

open APFOne.WeylStep APFOne.DiracWalk
open Complex (I)

theorem homeGate (x : Room) :
    (∃ z, Executes step (ask true) x z) ↔
    (see x.1.2 site site).1.1 ≠ 0 ∨ (see x.1.2 site site).2.2 ≠ 0 := by
  rw [ask,runOne]
  change gainPair true (x.1.2 site site) ≠ zeroJ ↔ _
  simp [see,gainPair,zeroJ,Prod.ext_iff,Num4.ext_iff,Complex.ext_iff,toC]
  tauto

theorem edgeGate (x : Room) :
    (∃ z, Executes step (ask false) x z) ↔
    ∃ p, (see x.1.2 p peak).1.2 ≠ 0 ∨ (see x.1.2 p peak).2.2 ≠ 0 := by
  rw [ask,runOne]
  change (∃ p, TwoWays.secondOpen false (x.1.2 p peak)) ↔ _
  apply exists_congr
  intro p
  simp [see,toC,TwoWays.secondOpen,MarkWorld.SideOpen,Complex.ext_iff]
  tauto

theorem homeTest (c d : ℤ) (hd : d ≠ 0) : separates (signed c d served) served (ask true) := by
  unfold separates
  rw [homeGate,homeGate,(target c d).1,homeMix,ground]
  change (_ ∨ _) ∧ ¬ ((initial site site).1.1 ≠ 0 ∨ (initial site site).2.2 ≠ 0)
  rw [originValue]
  simp [hd]

theorem edgeTest (c d : ℤ) (hd : d ≠ 0) :
    separates (signed c d (move91 served)) (move91 served) (ask false) := by
  unfold separates
  rw [edgeGate,edgeGate,(target c d).2.1,free]
  constructor
  · refine ⟨site,Or.inr ?_⟩
    rw [(highAfter _ _).2]
    simp [hd]
  · rintro ⟨p,f⟩
    by_cases h : p = site
    · subst p; simp [highRound.2] at f
    have t : stays (round initial) :=
      staysMove (staysMove (staysMove (lone initial offHome).1 1) 2) 0
    simp [t p peak h] at f
end

end Seeker.Profile210
