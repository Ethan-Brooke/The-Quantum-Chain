/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_a_second_way_with_two_live_positions_has_a_one_sided_leading_edge
title: An arbitrary original source column propagates with a pure leading edge as soon as more than one site is occupied
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: An arbitrary original source column propagates with a pure leading edge as soon as more than one site is occupied. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheFirstRowRepeatedForComparison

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
open APFPaper6.TwoWaysGrid (tickFirst swapJ madeFirstF madeSecondF onlyAtJ)
open APFPaper6.MarkGrid (tickField)
open APFPaper6.MarkWorld (relay)

theorem fromSolo {F : JField} (s : solo F) (k : Fin 3) :
    solo (tickSecond k F) ∨ rim (tickSecond k F) := by
  obtain ⟨q,z⟩ := s
  by_cases e : ∀ p, tickSecond k F p (ahead k q) = zeroJ
  · left
    refine ⟨behind k q,?_⟩
    intro p v n
    by_cases a : v = ahead k q
    · rw [a,e]
    have x : behind k v ≠ q := fun t => a ((forth k v).symm.trans (congrArg (ahead k) t))
    have y : ahead k v ≠ q := fun t => n ((Mirror209.back k v).symm.trans (congrArg (behind k) t))
    simp [tickSecond,tickField,z _ _ x,z _ _ y,zeroJ,relay]
  push Not at e
  obtain ⟨p,t⟩ := e
  right
  apply Or.inr
  refine ⟨p,ahead k q,t,?_,farZero k (fun u v lt => z u v (by rintro rfl; exact lt_irrefl _ lt))⟩
  have n : ahead k (ahead k q) ≠ q := by
    intro d
    have j := congrArg height d
    rw [(neighbors _ k).2,(neighbors _ k).2] at j
    omega
  intro r
  simp [column,tickSecond,tickField,z _ _ n,zeroJ,relay]

theorem limit {j : Fin 3} {F : JField} (s : Seeded j F) : solo F ∨ rim F := by
  induction s with
  | seed _ h => exact Or.inl h
  | tick _ ih => exact ih.elim (fun b => fromSolo b _) (fun b => Or.inr (nextRim b _))

theorem notSolo {F : JField} (s : two (see F)) (h : solo F) : False := by
  obtain ⟨q,z⟩ := h
  obtain ⟨r,t,n,a,b⟩ := s
  by_cases w : r = q
  · exact b ((zeroRead _).mpr (z site t (by subst q; exact Ne.symm n)))
  exact a ((zeroRead _).mpr (z site r w))

theorem beforeTick {k : Fin 3} {F : JField} {d : ℤ} (s : Seeded (k+1) F)
    (e : wide d (see F)) (p : 0 < d) :
    ∃ G, see F = move (k+1) (see G) ∧ Seeded k G ∧ wide (d-2) (see G) := by
  generalize hj : k+1 = j at s
  cases s with
  | seed _ h => exact (notSolo (distinctSites e p) h).elim
  | @tick G i h =>
    have eq : k = i := add_right_cancel hj
    subst i
    rw [tickReads] at e
    exact ⟨G,tickReads _ _,h,backWidth e⟩

theorem beforeRound {F : JField} (h : Seeded 0 F) (s : stays (see F)) (w : wide 12 (see F)) :
    ∃ G, see F = Mirror209.round (see G) ∧ stays (see G) ∧ rim G := by
  obtain ⟨A,a,b,c⟩ := beforeTick (k := 2) h w (by decide)
  obtain ⟨B,d,e,f⟩ := beforeTick (k := 1) b c (by decide)
  obtain ⟨G,g,i,j⟩ := beforeTick (k := 0) e f (by decide)
  rw [d,g] at a
  rw [a] at s
  exact ⟨G,a,backStays (backStays (backStays s)),
    (limit i).resolve_left (notSolo (distinctSites j (by decide)))⟩

end

end Seeker.Mark216
