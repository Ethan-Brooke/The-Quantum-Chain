/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_TheSourceJoinForRegisteredLocalActions
title: Source join in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, SourceJoin146.lean and its original source and build records.
statement: Defines source join data for registered local actions, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_binding_statements_for_registered_local_actions
import Theorems.Thm_APFSeeker_the_source_map_statements_for_registered_local_actions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open APFPaper6.TwoWaysGrid (pairF JField)

open Seeker.Dispatch (Room)

open Seeker.Split146 (whereAt endpoint spent)

open Seeker.SourceCut146 (acquire response point up down negDown)

open Seeker.Address146 (move)

open Seeker.HomeMove146 (out)

open Seeker.TwoHomes145 (remote)

open Seeker.SourceMap146 (extractLeft extractRight scaled)

open Seeker.FieldLap130 (singleLap)

namespace Seeker.SourceJoin146

noncomputable def start (a : Bool) := response a (whereAt a) true (occTwo (whereAt a))

def composite (l r : Room) : JField := pairF (scaled (extractLeft l.1.2)) (extractRight r.1.2)

def solo (a : Bool) : List Bool → Room → Room
  | [], s => s
  | k :: ks, s => solo a ks (if k = a then out a s else s)

def localSteps (a : Bool) : List Bool → Word Fr gTwo gTwo
  | [] => .nil _
  | k :: ks => if k = a then (move (whereAt a) a).append (localSteps a ks) else localSteps a ks

def individual (a : Bool) (ks : List Bool) := (acquire a (whereAt a) true).append (localSteps a ks)

end Seeker.SourceJoin146
