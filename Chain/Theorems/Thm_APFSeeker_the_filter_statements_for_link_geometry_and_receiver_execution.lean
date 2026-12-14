/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_filter_statements_for_link_geometry_and_receiver_execution
title: Filter in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Filter142.lean and its original source and build records.
statement: Establishes filter results for link geometry and receiver execution, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheFilterForLinkGeometryAndReceiverExecution

set_option autoImplicit false

namespace Seeker.Filter142

open APFOne APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid

open APFOne.TicksBeforePair (site)

open Seeker.Native142 (slice seed next axis)

theorem makeOpens : openFirstAt site true (slice seed) :=
  ⟨site, by change (slice seed site site).1 ≠ _; decide +kernel⟩

theorem makeCut : madeFirstF site true (slice seed) = slice cut := by
  funext p q
  by_cases h : p = site <;> by_cases e : q = site <;>
    simp [madeFirstF, slice, cut, h, e]; rfl

theorem law (L : LinksQ) (n : Nat) :
    APFSib.Links.tickFirstThrough (axis n) (L (axis n)) (state n L) = state (n+1) L :=
  Native142.sliceTick _ _ _

theorem tubeValue : value (Geometry142.link false) 8 probe = (⟨0,0,0,0⟩,⟨0,0,8,0⟩) := by
  decide +kernel

theorem shearValue : value (Geometry142.link true) 8 probe = zeroJ := by
  decide +kernel

theorem guard (s : Bool) : openFirstAt probe false (state 8 (Geometry142.link s)) ↔ s = false := by
  cases s
  · apply iff_of_true _ rfl
    exact ⟨site, by change (slice _ probe site).2 ≠ _; simp [slice,tubeValue]⟩
  · apply iff_of_false _ Bool.noConfusion
    rintro ⟨q,h⟩
    change (slice _ probe q).2 ≠ _ at h
    by_cases e : q = site <;> simp [slice,e,shearValue,zeroJ] at h

end Seeker.Filter142
