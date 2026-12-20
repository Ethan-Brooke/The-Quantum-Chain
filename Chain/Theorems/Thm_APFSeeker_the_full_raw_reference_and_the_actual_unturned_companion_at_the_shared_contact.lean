/-
APF Foundation Ledger — private research, Seeker 267
name: APFSeeker_the_full_raw_reference_and_the_actual_unturned_companion_at_the_shared_contact
title: The original turn exposes the same unturned side on the actual common prefix and fixes its complex heading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, APFOne, Reference252, Home263 and Order264.
statement: The original turn exposes the same unturned side on the actual common prefix and fixes its complex heading. Supplied original world and source. The source and native timing choices are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoExchangeSignsBeforeTheOriginalWrite

set_option autoImplicit false

namespace Seeker.Raw267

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

open APFMark.Inside (firstOf secondOf)
open Seeker.Timing247 (captured)
open Seeker.Contact249 (startRow)
open Seeker.Order264 (cross meet)
open Seeker.Reference252 (partnerOf beforeKnock)
open Seeker.Side251 (reading)

/-- Both approach choices have this very same prefix when the earlier order is fixed. -/
theorem originalReference (m : Memory) (i : Bool) :
    let s := src m
    let z := meet m
    let f := firstOf z.2
    Executes step (cross m i) s z ∧
    f = localRing s ∧ beforeKnock f = firstOf (captured s).2 ∧
    partnerOf f = secondOf z.2 ∧
    unturned f = reading (Return.settled s) 0 ∧
    reading z 1 = unturned f ∧
    current f = J (unturned f) ∧ J (unturned f) = headRead (entrance m true) := by
  intro s z f
  have raw : z.2 = (startRow s).2 := rfl
  have first : f = localRing s := congrArg firstOf raw
  have r := Reference252.earlierRing s
  obtain ⟨x,y,e,a,_⟩ := Reference252.contactReadings s
  have rot : current (localRing s) = J (unturned (localRing s)) := by
    rw [y]
    generalize current (localRing s) = d
    rcases d with ⟨j,k⟩
    cases j <;> cases k <;> rfl
  have eq := (Contact249.readSame (s := s) (t := entrance m true) rfl).1
  refine ⟨(Order264.merge m i).1,first,?_,?_,?_,?_,?_,?_⟩
  · rw [first]; exact r.1
  · rw [first,raw]; exact r.2.2
  · rw [first]; exact e
  · rw [first]
    exact a
  · rw [first]; exact rot
  · rw [first,← rot,x]; exact eq

theorem heading (m : Memory) : J (reference m) = headRead (entrance m true) := by
  obtain ⟨_,eq,_,_,_,_,_,h⟩ := originalReference m true
  rw [eq] at h
  exact h

end Seeker.Raw267
