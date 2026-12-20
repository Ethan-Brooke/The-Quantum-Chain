/-
APF Foundation Ledger — private research, Seeker 264
name: APFSeeker_TheWindowBeforeTheSecondWayFirstReturnsToAxisZero
title: A typed prefix ending before the second way ticks back to its original axis
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Gate258, Write259 and Probe262.
statement: A typed prefix ending before the second way ticks back to its original axis. Supplied original world and source. The two clock positions are offered.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_OneKnockAcrossOneFlightAtTheOriginalReceiver

set_option autoImplicit false

namespace Seeker.Order264

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord)
open Seeker.Past245 (W)
open Seeker.Knock132 (nativeWord after)
open Seeker.Contact249 (choose upper)
open Seeker.Past245 (twiceHere)
open Seeker.Timing247 (onset captured)
open Seeker.Arrival255 (src delay later)
open Seeker.Start256 (pause atTime savedBit watch remaining splitAfter)
open Seeker.Gate258 (lead arrive agrees)
open Seeker.Write259 (cleared focused)
open Seeker.Probe262 (gate ask spent)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.FieldLap130 (lap)
open Seeker.Match128 (six)

def beforeReturn : {g h : Ctx} → Fr g h → Prop
  | _, _, .grid _ (.tick2 c) => c.2 + 1 ≠ 0
  | _, _, _ => True

def window : {g h : Ctx} → Word Fr g h → Prop
  | _, _, .nil _ => True
  | _, _, .cons f w => beforeReturn f ∧ window w

def vacant {g : Ctx} (x : St g) : Prop :=
  Gate258.blank x ∧ (g.1.2 = 0 → ∀ p, x.1.2 p site = TwoWaysGrid.zeroJ)

def homeOnly (s : Finset (Rec gTwo)) : Prop :=
  ∀ j : TiedGrid.Rc, Sum.inl j ∈ s → j = Write259.key

end Seeker.Order264
