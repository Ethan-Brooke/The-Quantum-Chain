/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_two_separated_arrivals_force_an_actual_predecessor_in_the_second_way_trail
title: A possible aligned wave with two separated arrivals has a previous wave whose separation decreases by at most two
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: A possible aligned wave with two separated arrivals has a previous wave whose separation decreases by at most two. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheAgreementAboveAPlaceAndTheCubicSetOfKnocks

set_option autoImplicit false

namespace Seeker.Mark216
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond)
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete home)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Prepare150 (atPhase reached knocks nextPhase)
open Seeker.Lineage091 (move91 flightWord91)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open Seeker.Return215 APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

open Seeker.Coupling (height neighbors)
open APFPaper6.MarkGrid (ahead behind)

theorem incoming {X : Wave} {q : V3} {k : Fin 3} (h : (move k X site q).1 ≠ 0) :
    ∃ p, height q - 1 ≤ height p ∧ height p ≤ height q + 1 ∧ (X site p).1 ≠ 0 := by
  by_cases t : (X site (ahead k q)).1 = 0
  · refine ⟨behind k q, by rw [(neighbors _ _).1], by rw [(neighbors _ _).1]; omega, ?_⟩
    intro b
    apply h
    simp [move,cTick,cRelay,t,b]
  · exact ⟨ahead k q,by rw [(neighbors _ _).2]; omega,by rw [(neighbors _ _).2],t⟩

theorem backWidth {X : Wave} {d : ℤ} {k : Fin 3} (h : wide d (move k X)) :
    wide (d-2) X := by
  obtain ⟨p,q,l,a,b⟩ := h
  obtain ⟨u,e,_,s⟩ := incoming a
  obtain ⟨v,_,f,t⟩ := incoming b
  exact ⟨u,v,by omega,s,t⟩

theorem predecessor {X : Wave} {k : Fin 3} {d : ℤ} (h : possible (k+1) X)
    (e : wide d X) (p : 0 < d) :
    ∃ Y, X = move (k+1) Y ∧ possible k Y ∧ wide (d-2) Y := by
  obtain ⟨F,t,rfl⟩ := h
  have single (q : V3) (z : ∀ v, v ≠ q → F site v = zeroJ) : False := by
    obtain ⟨r,s,n,l,j⟩ := distinctSites e p
    by_cases f : r = q
    · exact j ((zeroRead _).mpr (z s (by subst q; exact Ne.symm n)))
    exact l ((zeroRead _).mpr (z r f))
  generalize hk : k+1 = j at t
  cases t with
  | side _ s =>
    obtain ⟨q,_,z,_⟩ := s
    exact (single q (z site)).elim
  | pair _ p q b J => exact (single q (by intro v n; simp [TwoWaysGrid.onlyAtJ,n])).elim
  | @more i G hh =>
    have ii : k = i := add_right_cancel hk
    subst i
    rw [tickReads] at e
    exact ⟨see G,tickReads _ _,⟨G,hh,rfl⟩,backWidth e⟩

end

end Seeker.Mark216
