/-
APF Foundation Ledger — private research, Seeker 271
name: APFSeeker_the_same_lower_contact_opens_on_both_inputs_but_changes_the_opposed_sum
title: The same selector accepts both inputs and the outgoing corner reads their diagonal difference
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Home263, Raw267, Remainder269 and Persistence270.
statement: The same selector accepts both inputs and the outgoing corner reads their diagonal difference. Supplied original world, source and schedules.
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

open Seeker.Home263 (outputField)
open Seeker.Fork240 (mix)

theorem picked (r : D) (e : Bool) :
    low (inlet r e) ≠ zeroJ.1 ∧ Source241.alive (back (inlet r e)) := by
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;> cases e <;> unfold Source241.alive <;> decide +kernel

theorem analyzer (j : Joint2) :
    mix (outputField (back j)) (pos true) (pos true) =
      (⟨8*(j.1.r-j.2.y+j.1.z+j.2.x),8*(j.1.x-j.2.z-j.1.y-j.2.r),0,0⟩,zeroJ.2) := by
  rw [outputField,(Fork240.mixedLaw _ _ _ _).1]
  apply Prod.ext
  · apply Num4.ext <;> simp [back,low,num,cmul] <;> ring
  · rfl

theorem answer (r : D) (e : Bool) :
    let z := output r
    mix (outputField (back (inlet r e))) (pos true) (pos true) =
      if e then zeroJ else (⟨512*z.1,512*z.2,0,0⟩,zeroJ.2) := by
  intro z
  rw [analyzer]
  unfold z
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;> cases e <;> decide +kernel

theorem signal (s : Room) (r : D) (e : Bool)
    (h : s.1.2 = outputField (back (inlet r e))) :
    runs hit (joined s) ↔ e = false := by
  change gainPair true (mix s.1.2 (pos true) (pos true)) ≠ zeroJ ↔ _
  rw [h,answer]
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;> cases e <;> decide +kernel

end Seeker.Witness271
