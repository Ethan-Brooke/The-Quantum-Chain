/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_TheSourceMapForRegisteredLocalActions
title: Source map in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, SourceMap146.lean and its original source and build records.
statement: Defines source map data for registered local actions, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_source_owner_statements_for_registered_local_actions

set_option autoImplicit false

open APFPaper6 APFPaper6.TurnRule3

open APFPaper6.TwoWaysGrid (JField pairF)

open APFOne.TicksBeforePair (site)

open Seeker.TwoHomes145 (remote)

open Seeker.SourceCut146 (point down negDown)

open Seeker.FieldLap130 (singleLap)

namespace Seeker.SourceMap146

def extractLeft (f : JField) (p : V3) : Num4 :=
  let j := f p site
  ⟨j.1.y,j.1.z,j.2.y,j.2.z⟩

def extractRight (f : JField) (q : V3) : Num4 :=
  let b := (f remote q).2
  ⟨-b.r,-b.x,-b.y,-b.z⟩

def scale32 : Num4 → Num4
  | ⟨r,i,s,t⟩ => ⟨32*r,32*i,32*s,32*t⟩

def scaled (u : V3 → Num4) (p : V3) := scale32 (u p)

end Seeker.SourceMap146
