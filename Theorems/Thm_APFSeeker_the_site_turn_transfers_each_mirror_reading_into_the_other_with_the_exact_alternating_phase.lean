/-
APF Foundation Ledger — private research, Seeker 213
name: APFSeeker_the_site_turn_transfers_each_mirror_reading_into_the_other_with_the_exact_alternating_phase
title: A symbolic site rotation gives an exact two-hand coupling on the occupied parity, before the free round
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Builder 757 and 760, Sib 510, Seeker 209 and 212.
statement: A symbolic site rotation gives an exact two-hand coupling on the occupied parity, before the free round. All physical claims concern the given original service and the specified field reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_finite_field_reading_transports_by_the_exact_complex_symbol_at_every_momentum
import Theorems.Thm_APFSeeker_the_parity_of_the_actual_flight_folds_the_count_sign_into_the_other_momentum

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

theorem transform (a b : Momentum) (F : Packet) (h : bounded F) (c d z : ℂ)
    (hz : ∀ p, F p ≠ 0 → ph a p * signAt p = z * ph b p) :
    reading a (turnAt c d F) = couple c d z (reading a F) (reading b F) := by
  obtain ⟨x,y⟩ := sums a F h
  obtain ⟨u,v⟩ := sums b F h
  have t : HasSum (fun p => ph a p * (turnAt c d F p).1)
      (c*(reading a F).1 + I*d*z*(reading b F).2) := by
    refine ((x.mul_left _).add (v.mul_left _)).congr_fun ?_
    intro p
    by_cases e : F p = 0
    · simp [turnAt,spin,e]
    simp only [turnAt,spin]
    linear_combination I*d*(F p).2 * hz p e
  have l : HasSum (fun p => ph a p * (turnAt c d F p).2)
      (c*(reading a F).2 + I*d*z*(reading b F).1) := by
    refine ((y.mul_left _).add (u.mul_left _)).congr_fun ?_
    intro p
    by_cases e : F p = 0
    · simp [turnAt,spin,e]
    simp only [turnAt,spin]
    linear_combination I*d*(F p).1 * hz p e
  exact Prod.ext t.tsum_eq l.tsum_eq

theorem paired (a : Momentum) (F : Packet) (h : bounded F) (j : ℕ) (e : stripe j F)
    (c d : ℂ) :
    reading a (turnAt c d F) =
      couple c d (parityUnit j) (reading a F) (reading (shifted a) F) ∧
    reading (shifted a) (turnAt c d F) =
      couple c d (otherUnit j) (reading (shifted a) F) (reading a F) := by
  have r (p : V3) (h : F p ≠ 0) : height p % 2 = (j:ℤ) % 2 :=
    Classical.byContradiction fun t => h (e p t)
  exact ⟨transform _ _ _ h _ _ _ (fun p l => (signTimes a j p (r p l)).1),
    transform _ _ _ h _ _ _ (fun p l => (signTimes a j p (r p l)).2)⟩

theorem finiteTurn (c d : ℂ) (F : Packet) (h : bounded F) : bounded (turnAt c d F) := by
  obtain ⟨S,e⟩ := h
  exact ⟨S,fun p hp => by simp [turnAt,spin,e _ hp]⟩

theorem changeFrame (c d : ℂ) (n : ℕ) (v w : C2) :
    couple c d (parityUnit n) v w =
      c • v + (I*d*parityUnit n) • cGz w ∧
    couple c d (otherUnit n) w v =
      c • w + (I*d*otherUnit n) • cGz v ∧ parityUnit n * otherUnit n = 1 := by
  exact ⟨rfl,rfl,by unfold parityUnit otherUnit; split <;> simp [I_mul_I]⟩
end

end Seeker.Hands213
