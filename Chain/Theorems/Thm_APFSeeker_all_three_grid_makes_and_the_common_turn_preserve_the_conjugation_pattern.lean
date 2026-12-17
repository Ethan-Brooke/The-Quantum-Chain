/-
APF Foundation Ledger — private research, Seeker 215
name: APFSeeker_all_three_grid_makes_and_the_common_turn_preserve_the_conjugation_pattern
title: All masks preserve the same phase and a common turn negates it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, APFOne, Dirac walk row 1655, mirror row 1982, Seeker 213 and 214.
statement: All masks preserve the same phase and a common turn negates it. The original supplied trial and the shifted readings are fixed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_finite_box_grows_by_at_most_the_two_neighbor_images_of_one_tick

set_option autoImplicit false
namespace Seeker.Return215
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madeFirstF madeSecondF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Coupling (height)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

theorem project (F G : JField) (h : native F)
    (same : ∀ p q, F p q = zeroJ → G p q = zeroJ)
    (law : ∀ p q c, jointLaw c (F p q) → jointLaw c (G p q)) :
    native G := by
  obtain ⟨⟨s,e⟩,c,hc,a⟩ := h
  exact ⟨⟨s,fun p q z => same p q (e p q z)⟩,c,hc,fun p q => law p q _ (a p q)⟩

theorem filtered (p : V3) (b : Bool) (F : JField) (h : native F) :
    native (madeFirstF p b F) ∧ native (madeSecondF p b F) ∧
    native (onlyAtJ p p (gainPair b (F p p))) := by
  refine ⟨project F _ h ?_ ?_,project F _ h ?_ ?_,project F _ h ?_ ?_⟩
  · intro a q hz
    by_cases he : a = p
    · subst a; cases b <;> simp [madeFirstF,hz,TwoWays.gainFirst,zeroJ]
    · simp [madeFirstF,he]
  · intro a q c r
    by_cases he : a = p
    · subst a
      cases b <;> simp [madeFirstF,TwoWays.gainFirst,jointLaw,rowLaw,toC] at r ⊢ <;> tauto
    · simpa only [madeFirstF,if_neg he] using lawZero c
  · intro a q hz
    by_cases he : q = p
    · subst q; cases b <;> simp [madeSecondF,hz,TwoWays.gainSecond,MarkWorld.partOn,zeroJ]
    · simp [madeSecondF,he]
  · intro a q c r
    by_cases he : q = p
    · subst q
      cases b <;> simp [madeSecondF,TwoWays.gainSecond,MarkWorld.partOn,jointLaw,rowLaw,toC] at r ⊢ <;> tauto
    · simpa only [madeSecondF,if_neg he] using lawZero c
  · intro a q hz
    by_cases he : a = p ∧ q = p
    · obtain ⟨ha,hq⟩ := he; subst a; subst q
      cases b <;> simp [onlyAtJ,hz,gainPair,zeroJ]
    · simp only [onlyAtJ,if_neg he]
  · intro a q c r
    by_cases he : a = p ∧ q = p
    · obtain ⟨ha,hq⟩ := he; subst a; subst q
      cases b <;> simp [onlyAtJ,gainPair,jointLaw,rowLaw,toC] at r ⊢ <;> tauto
    · simpa only [onlyAtJ,if_neg he] using lawZero c

theorem turned (c : ℂ) (x : Num4) (h : rowLaw c x) :
    rowLaw (-c) (turnInPlace uTurn x) := by
  have e : toC (turnInPlace uTurn x) = (I * (toC x).1,I * (toC x).2) := by
    rw [turn_eq]
    apply Prod.ext <;> simp [toC] <;> ring_nf <;> simp [I_sq]
  unfold rowLaw
  rw [e]
  dsimp only
  exact ⟨by rw [map_mul,conj_I,h.1]; ring,by rw [map_mul,conj_I,h.2]; ring⟩

theorem turnAll (F : JField) (h : native F) : native (turnField F) := by
  obtain ⟨⟨s,e⟩,c,hc,a⟩ := h
  refine ⟨⟨s,?_⟩,-c,?_,?_⟩
  · intro p q z
    simp [turnField,turnJ,turn_eq,e p q z,zeroJ]
  · rcases hc with rfl|rfl|rfl|rfl <;> simp [unitFour]
  · intro p q
    rw [neg_mul,neg_mul]
    exact ⟨turned _ _ (a p q).1,turned _ _ (a p q).2⟩
end

end Seeker.Return215
