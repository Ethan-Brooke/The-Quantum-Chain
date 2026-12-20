/-
APF Foundation Ledger — private research, Seeker 271
name: APFSeeker_five_more_ticks_take_the_selected_row_back_to_the_two_home_rows
title: Five first way ticks refocus the measured row at home in both original slots
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Home263, Raw267, Remainder269 and Persistence270.
statement: Five first way ticks refocus the measured row at home in both original slots. Supplied original world, source and schedules.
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

open Seeker.Home263 (column view addTick combine lapOne)

theorem fivePulse (a b : ℤ) : lastFive (pulse a b) site = ⟨2*b,-2*a,2*a,2*b⟩ := by
  have a1 : lastFive (pulse 1 0) site = ⟨0,-2,2,0⟩ := by decide +kernel
  have lin : pulse a b = fun p => combine a b 0 0 (pulse 1 0 p) (pulse 1 0 p) := by
    funext p
    simp only [pulse]
    split <;> simp [combine,num,cmul]
  have h : lastFive (pulse a b) site = combine a b 0 0
      (lastFive (pulse 1 0) site) (lastFive (pulse 1 0) site) := by
    rw [lin]
    simp only [lastFive,FieldLap130.singleLap,addTick]
  rw [h,a1]
  apply Num4.ext <;> simp [combine,num,cmul] <;> ring

theorem homeReturn (j : Joint2) :
    (lapOne (tickFirst 0 (tickFirst 2 (selected j)))) site = onlyAtJ site site (back j) site := by
  funext q
  apply Home263.both
  intro s
  change column s q (lapOne (tickFirst 0 (tickFirst 2 (selected j)))) site = _
  simp only [lapOne,Home263.onTick]
  change lastFive (column s q (selected j)) site = _
  by_cases h : q = site
  · subst q
    let z := low j
    have u : column s site (selected j) =
        pulse (if s then z.r else z.y) (if s then z.x else z.z) := by
      funext p
      by_cases hp : p = pos false <;> cases s <;>
        simp [pulse,column,view,selected,stamp,zeroJ,swapJ,hp,z]
    rw [u,fivePulse]
    cases s <;> apply Num4.ext <;> simp [onlyAtJ,z,view,swapJ,back,num,cmul]
  · have u : column s q (selected j) = pulse 0 0 := by
      funext p
      cases s <;> simp [column,view,selected,h,swapJ,zeroJ,pulse]
    rw [u,fivePulse]
    cases s <;> simp [onlyAtJ,h,view,swapJ,zeroJ]

end Seeker.Witness271
