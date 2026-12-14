/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_TheSourceCutForRegisteredLocalActions
title: Source cut in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, SourceCut146.lean and its original source and build records.
statement: Defines source cut data for registered local actions, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_identity_statements_for_service_at_two_homes

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (Room keys)

open Seeker.TwoHomes145 (remote closed arrived checked)

open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ openAt madeF)

namespace Seeker.SourceCut146

def remoteJ : TwoWays.Joint2 := (⟨0,0,0,-16⟩,⟨0,16,0,0⟩)

def localOpen (w s : Bool) (j : TwoWays.Joint2) : Prop :=
  if w then TwoWays.firstOpen s j else TwoWays.secondOpen s j

def part (w s : Bool) (j : TwoWays.Joint2) : TwoWays.Joint2 :=
  if w then TwoWays.gainFirst s j else TwoWays.gainSecond s j

private instance decideLocal (w s : Bool) (j : TwoWays.Joint2) : Decidable (localOpen w s j) := by
  cases w <;> cases s <;> dsimp [localOpen,TwoWays.firstOpen,TwoWays.secondOpen,MarkWorld.SideOpen] <;> infer_instance

def acquire (w : Bool) (p : V3) (s : Bool) : Word Fr gTwo gTwo :=
  .cons (.grid _ (.mk (0,0) w p s)) (.single (.grid _ (.rd (0,0) w p s)))

def response (w : Bool) (p : V3) (s : Bool) (x : Room) : Room :=
  act (.grid _ (.mk (0,0) w p s)) x

def pairWord (w : Bool) (p q : V3) (s t : Bool) := (acquire w p s).append (acquire (!w) q t)

end Seeker.SourceCut146
