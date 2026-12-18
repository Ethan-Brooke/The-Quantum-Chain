/-
APF Foundation Ledger — private research, Seeker 274
name: APFSeeker_the_second_way_can_execute_the_first_way_filter_in_transposed_coordinates
title: The second six tick operation is the first in transposed field coordinates
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272 and Choice273.
statement: The second six tick operation is the first in transposed field coordinates. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoPriorRecordsFromOnePhysicalStart

set_option autoImplicit false

namespace Seeker.Request274

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open APFOne.FieldContinuation (Tree answer terminal)
open Seeker.Source241 (written)
open Seeker.Fork240 (ready history)
open Seeker.Arrival255 (src)
open Seeker.Past245 (W)
open Seeker.Witness271 (four slot back inlet carry crossed lower low)
open Seeker.Fork240 (hops joined both endRoom finish close takeSide after first singleTest
  test readBoth entry check pos keeps readIff firstRun keptTask notPair freeHops)
open Seeker.Home263 (start toStart)
open Seeker.Home263 (outputField)
open Seeker.Raw267 (reference)
open Seeker.Contact272 (front atFirst atSecond checkTwo firstDone)
open Seeker.Choice273 (parallelRead parallelMake parallelTest parallelKey backHome returnFlight)
open APFPaper6.TwoWays (Joint2)
open Seeker.FieldLap130 (lap afterLap)
open Seeker.TickOrbit101 (tick clock)

open TwoWaysGrid (madeFirstF madeSecondF)
open Seeker.Home263 (lapOne)

theorem flipFilter (F : JField) :
    flip (madeSecondF (pos false) false F) =
      madeFirstF (pos false) false (flip F) := by
  funext p q
  by_cases h : p = pos false <;>
    simp [flip,madeFirstF,madeSecondF,TwoWays.gainFirst,TwoWays.gainSecond,
      MarkWorld.partOn,swapJ,h,zeroJ]

theorem flipPoint (j : Joint2) :
    flip (onlyAtJ site site j) = onlyAtJ site site (swapJ j) := by
  funext p q
  by_cases h : p = site <;> by_cases k : q = site <;>
    simp [flip,onlyAtJ,swapJ,h,k,zeroJ]

theorem secondField (x : Room) :
    flip (secondCross x).1.2 = lapOne (tickFirst 0 (tickFirst 2
      (madeFirstF (pos false) false (tickFirst 1 (flip x.1.2))))) := by
  change tickFirst 0 (tickFirst 2 (tickFirst 1 (tickFirst 0 (tickFirst 2
    (flip (madeSecondF (pos false) false (tickSecond 1 x.1.2))))))) = _
  rw [flipFilter]
  rfl

theorem secondOpen (x : Room) (h : low (swapJ (x.1.2 site site)) ≠ zeroJ.1) :
    runs secondLow (act (tick .first) x) := by
  refine ⟨site,?_⟩
  change TwoWays.secondOpen false (tickSecond 1 x.1.2 site (pos false))
  simp [TwoWays.secondOpen,MarkWorld.SideOpen,tickField,tickSecond,MarkWorld.relay,
    low,swapJ,zeroJ,Num4.ext_iff,MarkGrid.ahead,pos,site] at h ⊢
  omega

end Seeker.Request274
