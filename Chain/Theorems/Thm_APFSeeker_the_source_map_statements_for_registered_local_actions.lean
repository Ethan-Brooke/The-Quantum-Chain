/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_the_source_map_statements_for_registered_local_actions
title: Source map in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, SourceMap146.lean and its original source and build records.
statement: Establishes source map results for registered local actions, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheSourceMapForRegisteredLocalActions

set_option autoImplicit false

open APFPaper6 APFPaper6.TurnRule3

open APFPaper6.TwoWaysGrid (JField pairF)

open APFOne.TicksBeforePair (site)

open Seeker.TwoHomes145 (remote)

open Seeker.SourceCut146 (point down negDown)

open Seeker.FieldLap130 (singleLap)

namespace Seeker.SourceMap146

theorem left (u : V3 → Num4) : extractLeft (pairF u (point site down)) = u := by
  funext p
  cases h : u p
  simp [extractLeft,pairF,point,down,h,TwoWays.pairOf,TwoWays.cmul]

theorem right (v : V3 → Num4) : extractRight (pairF (point remote negDown) v) = v := by
  funext q
  cases h : v q
  simp [extractRight,pairF,point,negDown,h,TwoWays.pairOf,TwoWays.cmul]

theorem tick (k : Fin 3) (u : V3 → Num4) :
    MarkGrid.tickField k (scaled u) = scaled (MarkGrid.tickField k u) := by
  funext p
  apply Num4.ext <;> simp [MarkGrid.tickField,scaled,scale32,MarkWorld.relay,Int.mul_add,Int.mul_sub]

theorem lap (u : V3 → Num4) : singleLap (scaled u) = scaled (singleLap u) := by
  simp only [singleLap,tick]

end Seeker.SourceMap146
