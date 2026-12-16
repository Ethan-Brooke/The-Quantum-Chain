/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_the_real_momentum_readings_determine_the_values_of_each_finite_packet
title: Every finite packet is determined up to the same common gain by its readings at real momenta
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: Every finite packet is determined up to the same common gain by its readings at real momenta. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_real_momentum_shifts_separate_any_two_distinct_positions_of_the_grid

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

theorem isolate (p : V3) (S : Finset V3) (u : p ∉ S) (f : V3 → ℂ)
    (h : ∀ a, ph (kC 1 a) p * f p + ∑ q ∈ S, ph (kC 1 a) q * f q = 0) : f p = 0 := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have e := h 0
    rw [Finset.sum_empty,add_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (Complex.exp_ne_zero _)
  | @insert v S ne ih =>
    have np : p ≠ v := by intro e; apply u; simp [e]
    have free : p ∉ S := fun a => u (Finset.mem_insert_of_mem a)
    obtain ⟨b,sep⟩ := shiftSep p v np
    let g (q : V3) := (ph (kC 1 b) q - ph (kC 1 b) v) * f q
    have e : g p = 0 := by
      apply ih free
      intro a
      have a₁ := h (a+b)
      have a₂ := h a
      rw [Finset.sum_insert ne] at a₁ a₂
      have sum : (∑ q ∈ S, ph (kC 1 a) q * g q) =
          (∑ q ∈ S, ph (kC 1 (a+b)) q * f q) -
          ph (kC 1 b) v * (∑ q ∈ S, ph (kC 1 a) q * f q) := by
        rw [Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro q _
        rw [shiftAdd]
        dsimp [g]
        ring
      rw [sum]
      dsimp only [g]
      rw [shiftAdd a b p,shiftAdd a b v] at a₁
      linear_combination a₁ - ph (kC 1 b) v * a₂
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr sep)

theorem single (f g : V3 → ℂ) (S : Finset V3)
    (s : ∀ q, q ∉ S → f q = 0 ∧ g q = 0) (d : ℂ)
    (h : ∀ a, (∑' q, ph (kC 1 a) q * f q) = d * (∑' q, ph (kC 1 a) q * g q)) (p : V3) :
    f p = d * g p := by
  classical
  by_cases v : p ∈ S
  · apply sub_eq_zero.mp
    apply isolate p (S.erase p) (Finset.notMem_erase _ _) (fun q => f q - d*g q)
    intro a
    have eq := h a
    rw [tsum_eq_sum (s := S) (fun q n => by rw [(s q n).1,mul_zero]),
        tsum_eq_sum (s := S) (fun q n => by rw [(s q n).2,mul_zero])] at eq
    rw [Finset.add_sum_erase S (fun q => ph (kC 1 a) q * (f q - d*g q)) v, ← sub_eq_zero.mpr eq, Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [(s p v).1,(s p v).2,mul_zero]

theorem determine {F G : Packet} (f : bounded F) (g : bounded G) (d : ℂ)
    (h : ∀ a, reading (kC 1 a) F = d • reading (kC 1 a) G) :
    ∀ q, F q = d • G q := by
  classical
  obtain ⟨S,e⟩ := f
  obtain ⟨T,t⟩ := g
  have off (p : V3) (n : p ∉ S ∪ T) : F p = 0 ∧ G p = 0 :=
    ⟨e p (fun a => n (Finset.mem_union_left T a)),t p (fun a => n (Finset.mem_union_right S a))⟩
  intro q
  apply Prod.ext
  · exact single (fun p => (F p).1) (fun p => (G p).1) (S ∪ T)
      (fun p n => by rw [(off p n).1,(off p n).2]; exact ⟨rfl,rfl⟩) d
      (fun a => congrArg Prod.fst (h a)) q
  · exact single (fun p => (F p).2) (fun p => (G p).2) (S ∪ T)
      (fun p n => by rw [(off p n).1,(off p n).2]; exact ⟨rfl,rfl⟩) d
      (fun a => congrArg Prod.snd (h a)) q

end

end Seeker.Mark216
