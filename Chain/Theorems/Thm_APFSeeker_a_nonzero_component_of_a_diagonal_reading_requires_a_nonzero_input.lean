/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_a_nonzero_component_of_a_diagonal_reading_requires_a_nonzero_input
title: A successful diagonal guard implies that the original single or paired guard passes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: A successful diagonal guard implies that the original single or paired guard passes. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_AlternatingDiagonalReadingsOfTheTravelingPair

set_option autoImplicit false

namespace Seeker.Choice273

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
open Seeker.Witness271 (four five slot atGate matched)
open Seeker.Fork240 (hops joined both endRoom finish close takeSide after first singleTest
  test readBoth entry check pos keeps readIff firstRun keptTask notPair freeHops)
open Seeker.Witness271 (back inlet serves bothOrders)
open Seeker.Home263 (outputField)
open Seeker.Raw267 (reference)
open Seeker.Contact272 (completed reached front atFirst atSecond checkTwo contacts firstDone)

theorem openFirst (s : Bool) {u v : TwoWays.Joint2} {k : ℤ}
    (h : view 1 k u = view 2 0 v) (o : TwoWays.firstOpen s v) : TwoWays.firstOpen s u := by
  cases s <;> simp [view,line,TwoWays.firstOpen,Num4.ext_iff] at h o ⊢ <;>
    intro p q r t <;> simp [p,q,r,t] at h <;> omega

theorem openSecond (s : Bool) {u v : TwoWays.Joint2} {k : ℤ}
    (h : view 1 k u = view 2 0 v) (o : TwoWays.secondOpen s v) : TwoWays.secondOpen s u := by
  cases s <;> simp [view,line,TwoWays.secondOpen,MarkWorld.SideOpen,Num4.ext_iff] at h o ⊢ <;>
    by_contra! bad <;> obtain ⟨⟨p,q⟩,⟨r,t⟩⟩ := bad <;> simp [p,q,r,t] at h <;> omega

theorem openPair (s : Bool) {u v : TwoWays.Joint2} {k : ℤ}
    (h : view 1 k u = view 2 0 v) (o : TwoWaysGrid.pairOpen s v) : TwoWaysGrid.pairOpen s u := by
  cases s <;> simp [view,line,TwoWaysGrid.pairOpen,gainPair,zeroJ,Num4.ext_iff] at h o ⊢ <;>
    intro p q r t <;> simp [p,q,r,t] at h <;> omega

end Seeker.Choice273
