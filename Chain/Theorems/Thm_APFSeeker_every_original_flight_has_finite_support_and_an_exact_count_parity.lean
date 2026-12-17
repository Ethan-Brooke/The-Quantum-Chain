/-
APF Foundation Ledger — private research, Seeker 213
name: APFSeeker_every_original_flight_has_finite_support_and_an_exact_count_parity
title: The reached grid supplies both rows on one count parity with finite support at every round
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Builder 757 and 760, Sib 510, Seeker 209 and 212.
statement: The reached grid supplies both rows on one count parity with finite support at every round. All physical claims concern the given original service and the specified field reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoMomentumReadingsOfTheSameLocalizedB06Flight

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

theorem finiteTick (F : Packet) (h : bounded F) (k : Fin 3) : bounded (cTick k F) := by
  classical
  obtain ⟨S,e⟩ := h
  refine ⟨S.image (ahead k) ∪ S.image (behind k),fun p hp => ?_⟩
  have hb : behind k p ∉ S := fun v => hp (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨_,v,(forward k).right_inv p⟩))
  have ha : ahead k p ∉ S := fun v => hp (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨_,v,(forward k).left_inv p⟩))
  simp [cTick,cRelay,e _ hb,e _ ha]

theorem finiteWave (v : C2) (n : ℕ) : bounded (wave v n) := by
  induction n with
  | zero =>
    refine ⟨{site}, fun p hp => ?_⟩
    simp at hp
    simp [wave,start,hp]
  | succ n ih =>
    rw [wave,Function.iterate_succ_apply']
    exact finiteTick _ (finiteTick _ (finiteTick _ ih 1) 2) 0

theorem stripeTick (j : ℕ) (F : Packet) (h : stripe j F) (k : Fin 3) :
    stripe (j+1) (cTick k F) := by
  intro p hp
  have f : height (behind k p) = height p - 1 := by
    fin_cases k <;> simp [height,behind] <;> ring
  have g : height (ahead k p) = height p + 1 := by
    fin_cases k <;> simp [height,ahead] <;> ring
  have hb : F (behind k p) = 0 := h _ (by omega)
  have ha : F (ahead k p) = 0 := h _ (by omega)
  simp [cTick,cRelay,hb,ha]

theorem stripeWave (v : C2) (n : ℕ) : stripe n (wave v n) := by
  induction n with
  | zero =>
    intro p hp
    have e : p ≠ site := by rintro rfl; simp [height,site] at hp
    simp [wave,start,e]
  | succ n ih =>
    rw [wave,Function.iterate_succ_apply']
    intro p hp
    exact stripeTick _ _ (stripeTick _ _ (stripeTick _ _ ih 1) 2) 0 p (by omega)

theorem actualEq (u : Bool) (n : ℕ) : actual u n = wave (loadRow u) n := by
  funext p
  exact alongRow u n p

theorem actualStep (u : Bool) (n : ℕ) : actual u (n+1) = cRound (actual u n) := by
  rw [actualEq,actualEq,wave,wave,Function.iterate_succ_apply']

theorem actualSpace (u : Bool) (n : ℕ) :
    bounded (actual u n) ∧ stripe n (actual u n) := by
  rw [actualEq]
  exact ⟨finiteWave _ _,stripeWave _ _⟩
end

end Seeker.Hands213
