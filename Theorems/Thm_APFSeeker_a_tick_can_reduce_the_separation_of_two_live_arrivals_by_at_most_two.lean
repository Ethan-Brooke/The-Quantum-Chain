/-
APF Foundation Ledger — private research, Seeker 213
name: APFSeeker_a_tick_can_reduce_the_separation_of_two_live_arrivals_by_at_most_two
title: A pair of live arrivals remains separated whenever their old height difference exceeds the two possible inward steps
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Builder 757 and 760, Sib 510, Seeker 209 and 212.
statement: A pair of live arrivals remains separated whenever their old height difference exceeds the two possible inward steps. All physical claims concern the given original service and the specified field reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheJointFieldOnTheUninterruptedFlightAndItsTwoSeparatedEnds

set_option autoImplicit false

namespace Seeker.Hands213
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.MarkGrid (ahead behind)
open APFOne.TicksBeforePair (site)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open Seeker.Trial150 (launch Complete)
open Seeker.Orbit101 (room101 laps101)
open Seeker.Coupling (height)
open Seeker.Relay212
open APFSib.MirrorNode
open Complex Matrix
noncomputable section

open Seeker.Coupling (neighbors)
open APFPaper6.TwoWaysGrid (zeroJ onlyAtJ)

theorem sends (X : Wave) (p : V3) (k : Fin 3) (h : (X site p).1 ≠ 0) :
    ∃ q, height p - 1 ≤ height q ∧ height q ≤ height p + 1 ∧ (move k X site q).1 ≠ 0 := by
  by_cases a : (move k X site (ahead k p)).1 = 0
  · refine ⟨behind k p,by rw [(neighbors _ _).1],by rw [(neighbors _ _).1]; omega,?_⟩
    intro b
    have f := congrArg Prod.fst a
    have g := congrArg Prod.snd b
    simp only [move,cTick,cRelay,back,forth,Prod.fst_zero,Prod.snd_zero] at f g
    apply h
    apply Prod.ext
    · change _ = (0 : ℂ)
      linear_combination (f + g) / 2
    · change _ = (0 : ℂ)
      apply mul_left_cancel₀ I_ne_zero
      linear_combination (f - g) / 2
  exact ⟨_,by rw [(neighbors _ _).2]; omega,by rw [(neighbors _ _).2],a⟩

theorem shrink {X : Wave} {r : ℤ} (h : wide r X) (k : Fin 3) :
    wide (r-2) (move k X) := by
  obtain ⟨p,q,f,t,g⟩ := h
  obtain ⟨u,a,_,x⟩ := sends X p k t
  obtain ⟨v,_,b,y⟩ := sends X q k g
  exact ⟨u,v,by omega,x,y⟩

theorem distinctSites {X : Wave} {r : ℤ} (h : wide r X) (a : 0 < r) : two X := by
  obtain ⟨u,v,e,t,g⟩ := h
  exact ⟨u,v,by rintro rfl; omega,fun s => t (congrArg Prod.fst s),
    fun s => g (congrArg Prod.fst s)⟩

theorem forcedFront {X : Wave} {k : Fin 3} {p : V3} (a : stays X) (b : high X p)
    (d : two X) (h : possible k X) : (X site p).2.2 = 0 := by
  obtain ⟨F,t,rfl⟩ := h
  have single (q : V3) (z : ∀ v, v ≠ q → F site v = zeroJ) : False := by
    obtain ⟨r,s,n,l,j⟩ := d
    by_cases f : r = q
    · exact j ((zeroRead _).mpr (z s (by subst q; exact Ne.symm n)))
    exact l ((zeroRead _).mpr (z r f))
  cases t with
  | side _ s =>
    obtain ⟨q,_,z,_⟩ := s
    exact (single q (z site)).elim
  | pair _ p q b J => exact (single q (by intro v n; simp [onlyAtJ,n])).elim
  | more t => exact exposed a b (rimMore t)
end

end Seeker.Hands213
