/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 160
name: APFSeeker_TheBandPickupForSerialRectangleReadings
title: Band pickup in the serial rectangle readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 160, BandPickup160.lean and its original source and build records.
statement: Defines band pickup data for serial rectangle readings, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_trial_statements_for_perpendicular_strip_reading

set_option autoImplicit false

namespace Seeker.BandPickup160

open APFOne APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld

open APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFSib.Links

open Seeker.Interference142 (zN)

open Seeker.Receiver142 (column component)

def level (p : V3) : ℤ := p.x - p.y - p.z

def toward (k : Fin 3) (p : V3) := if k=0 then ahead k p else behind k p

def openSide (b : Bool) (v : Num4) : Prop :=
  if b then ¬ (v.r = 0 ∧ v.x = 0) else ¬ (v.y = 0 ∧ v.z = 0)

def pureSide (b : Bool) (v : Num4) : Prop :=
  if b then (v.y = 0 ∧ v.z = 0) else (v.r = 0 ∧ v.x = 0)

def Front (b : Bool) (f : V3 → Num4) (c : V3) : Prop :=
  (∀ p, level c < level p → f p = zN) ∧ pureSide b (f c) ∧ openSide b (f c)

def tick7 (L : LinksQ) (f : JField) : JField :=
  let t := fun k => tickFirstThrough k (L k)
  t 2 (t 1 (t 0 (t 2 (t 1 (t 0 (t 2 (madeFirstF Receiver148.detector false f)))))))

def flight (s : StQ (Trial142.context 13)) : StQ (Trial142.context 20) :=
  actQO (Trial142.tick 19) (actQO (Trial142.tick 18) (actQO (Trial142.tick 17)
    (actQO (Trial142.tick 16) (actQO (Trial142.tick 15) (actQO (Trial142.tick 14)
      (actQO (Trial142.tick 13) s))))))

end Seeker.BandPickup160
