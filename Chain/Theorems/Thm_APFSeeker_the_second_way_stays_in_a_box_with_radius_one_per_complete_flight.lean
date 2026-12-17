/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_the_second_way_stays_in_a_box_with_radius_one_per_complete_flight
title: Every complete flight increases the occupied box radius by at most one on all three axes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: Every complete flight increases the occupied box radius by at most one on all three axes. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheAgreementAboveAPlaceAndTheCubicSetOfKnocks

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

open Seeker.Coupling (height neighbors)
open APFPaper6.MarkGrid (ahead behind)

theorem nearSource {X : Wave} {p q : V3} {k : Fin 3} (h : move k X p q ≠ 0) :
    ∃ r, (r = behind k q ∨ r = ahead k q) ∧ X p r ≠ 0 := by
  by_cases t : X p (ahead k q) = 0
  · refine ⟨behind k q,Or.inl rfl,?_⟩
    intro b
    apply h
    simp [move,cTick,cRelay,t,b]
  exact ⟨ahead k q,Or.inr rfl,t⟩

theorem inBox (n : ℕ) (q : V3) (e : flight n site q ≠ 0) : smallBox n q := by
  induction n generalizing q with
  | zero =>
    rw [atZero] at e
    have eq : q = site := by
      by_contra ne
      exact e (by simp [initial,see,impulse,TwoWaysGrid.onlyAtJ,ne,zeroJ,toC])
    subst q
    norm_num [site,smallBox]
  | succ n ih =>
    rw [advanceField,Mirror209.round] at e
    obtain ⟨p,hp,u⟩ := nearSource e
    obtain ⟨v,hv,t⟩ := nearSource u
    obtain ⟨w,hw,d⟩ := nearSource t
    have f := ih w d
    rcases hp with rfl|rfl <;> rcases hv with rfl|rfl <;> rcases hw with rfl|rfl <;>
      simp only [ahead,behind,smallBox] at f ⊢ <;> omega

theorem onlyHome {L n : ℕ} {q : V3} (h : 3 ≤ L) (r : n ≤ 2) (u : smallBox n q)
    (t : cube L q = true) : q = site := by
  have div (x : ℤ) (a : -(n:ℤ) ≤ x) (b : x ≤ n) (v : (L:ℤ) ∣ x) : x = 0 := by
    obtain ⟨k,rfl⟩ := v
    rcases lt_trichotomy k 0 with neg|eq|pos
    · have le := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ (L:ℤ) by omega)
      rw [mul_neg_one] at le
      omega
    · rw [eq,mul_zero]
    · have le := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ (L:ℤ) by omega)
      rw [mul_one] at le
      omega
  obtain ⟨x,y,z⟩ := q
  unfold cube at t
  rw [decide_eq_true_eq] at t
  obtain ⟨a,b,c,d,f,g⟩ := u
  have i := div x a b t.1
  have j := div y c d t.2.1
  have k := div z f g t.2.2
  rw [i,j,k]
  rfl

end

end Seeker.Mark216
