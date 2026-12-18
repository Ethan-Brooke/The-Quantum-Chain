/-
APF Foundation Ledger — private research, Seeker 271
name: APFSeeker_the_lower_side_uses_only_the_original_home_slice_after_one_tick
title: The selected lower row after one first tick reads exactly the original home slice
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Home263, Raw267, Remainder269 and Persistence270.
statement: The selected lower row after one first tick reads exactly the original home slice. Supplied original world, source and schedules.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheLowerWayContactBetweenTheEarlyChoiceAndTheOriginalService

set_option autoImplicit false

namespace Seeker.Witness271

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open Seeker.Raw267 (here reference rows)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Home263 (sectionAt toStart)
open Seeker.Fork240 (pos seed extra joined hit echo probe endRoom)
open Seeker.Write259 (make)
open Seeker.Past245 (W)

open Seeker.Pre128 (t0)
open APFPaper6.TwoWaysGrid (madeFirstF)

theorem lowerRow (F : JField) (q : V3) :
    (tickFirst 1 F (pos false) q).2 = low (F site q) := by
  change low (F (MarkGrid.ahead 1 (pos false)) q) = _
  rfl

theorem openLow (x : Room) (h : low (here x) ≠ zeroJ.1) :
    runs lower (act t0 x) := by
  refine ⟨site,?_⟩
  change (tickFirst 1 x.1.2 (pos false) site).2 ≠ zeroJ.1
  rw [lowerRow]
  exact h

theorem filterSlice (F : JField) (j : Joint2)
    (slice : F site = onlyAtJ site site j site) :
    madeFirstF (pos false) false (tickFirst 1 F) = selected j := by
  funext p q
  by_cases h : q = site
  · subst q
    simp [madeFirstF,TwoWays.gainFirst,lowerRow,slice,onlyAtJ,selected,stamp,zeroJ]
  · simp [madeFirstF,TwoWays.gainFirst,lowerRow,slice,onlyAtJ,selected,h,low,zeroJ]

theorem located (m : Memory) (e : Bool) :
    (start m true e).1.2 site = onlyAtJ site site (inlet (reference m) e) site := by
  rw [Home263.projected,Raw267.actualRows]
  rfl

end Seeker.Witness271
