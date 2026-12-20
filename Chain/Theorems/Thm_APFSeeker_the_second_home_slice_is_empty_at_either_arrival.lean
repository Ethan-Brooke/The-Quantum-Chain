/-
APF Foundation Ledger — private research, Seeker 264
name: APFSeeker_the_second_home_slice_is_empty_at_either_arrival
title: Arbitrary first way motion preserves the empty second home slice of the incoming source
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Gate258, Write259 and Probe262.
statement: Arbitrary first way motion preserves the empty second home slice of the incoming source. Supplied original world and source. The two clock positions are offered.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheWindowBeforeTheSecondWayFirstReturnsToAxisZero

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

open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst)
open APFPaper6.TurnRule3 (V3)

theorem inletEmpty (u : TwoWays.Joint2) : Loader244.inlet u site site = zeroJ := by
  rfl

theorem emptySource (m : Memory) (p : V3) :
    (src m).1.2 p site = zeroJ := by
  have a (i : Bool) : (Ancestry250.cutAt m i).1.2 site site = zeroJ :=
    inletEmpty (Contact249.packetAt (Ancestry250.gainFor m i) i)
  change Arrival255.loadField ((Ancestry250.cutAt m true).1.2 site)
    ((Ancestry250.cutAt m false).1.2 site) p site = _
  simp only [Arrival255.loadField,a]
  split_ifs <;> rfl

theorem firstKeeps (F : JField) (k : Fin 3)
    (e : ∀ p, F p site = zeroJ) (p : V3) :
    tickFirst k F p site = zeroJ := by
  simp only [tickFirst,MarkGrid.tickField,e]
  rfl

theorem atEither (m : Memory) (i : Bool) : vacant (arrive m i) := by
  refine ⟨(Gate258.incoming m i).1,?_⟩
  intro _
  rw [Gate258.grid]
  cases i
  · change ∀ p, tickFirst 0 (tickFirst 2 (tickFirst 1 (src m).1.2)) p site = zeroJ
    exact firstKeeps _ _ (firstKeeps _ _ (firstKeeps _ _ (emptySource m)))
  · exact emptySource m

end Seeker.Order264
