/-
APF Foundation Ledger — private research, Seeker 200
name: APFSeeker_the_two_cyclic_ticks_preserve_the_relative_parity_of_both_ways
title: Either half of the tied grid advances only its own spatial parity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 199 and 145, the original pair book, native clocks and word grammar, APFOne.OneParity.
statement: Either half of the tied grid advances only its own spatial parity. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_three_clock_phases_have_disjoint_spatial_parities_and_no_home_has_a_home_next_door

set_option autoImplicit false

namespace Seeker.Clock200

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)

variable {o : V3} {c : GCtx} {F : JField}

theorem leftStep (h : support o c F) :
    support o (c.1+1,c.2) (tickFirst (c.1+1) F) := by
  intro p q nz
  by_cases e : F (behind (c.1+1) p) q = zeroJ
  · by_cases a : F (ahead (c.1+1) p) q = zeroJ
    · apply False.elim
      apply nz
      simp only [tickFirst,MarkGrid.tickField,e,a]
      rfl
    · obtain ⟨l,r⟩ := h _ _ a
      exact ⟨stepAhead c.1 p l,r⟩
  · obtain ⟨l,r⟩ := h _ _ e
    exact ⟨stepBehind c.1 p l,r⟩

theorem rightStep (h : support o c F) :
    support o (c.1,c.2+1) (tickSecond (c.2+1) F) := by
  intro p q nz
  by_cases e : F p (behind (c.2+1) q) = zeroJ
  · by_cases a : F p (ahead (c.2+1) q) = zeroJ
    · apply False.elim
      apply nz
      simp only [tickSecond,MarkGrid.tickField,e,a]
      rfl
    · obtain ⟨l,r⟩ := h _ _ a
      exact ⟨l,stepAhead c.2 q r⟩
  · obtain ⟨l,r⟩ := h _ _ e
    exact ⟨l,stepBehind c.2 q r⟩

theorem phaseStep (h : support o c F) : support o c (turnField F) := by
  intro p q nz
  apply h p q
  intro e
  apply nz
  rw [turnField,e]
  rfl

end Seeker.Clock200
