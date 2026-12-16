/-
APF Foundation Ledger — private research, Seeker 213
name: APFSeeker_every_free_round_has_a_live_first_row_at_both_extreme_places
title: At every strictly positive number of rounds the first way stays home and the two uniquely extreme places have opposite live columns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Builder 757 and 760, Sib 510, Seeker 209 and 212.
statement: At every strictly positive number of rounds the first way stays home and the two uniquely extreme places have opposite live columns. All physical claims concern the given original service and the specified field reading.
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

theorem atZero : flight 0 = initial := by
  change see served.1.2 = initial
  rw [ground]
  rfl

theorem advanceField (n : ℕ) : flight (n+1) = Mirror209.round (flight n) := by
  unfold flight room101
  dsimp only
  rw [Function.iterate_succ_apply']
  simp only [LoadedInlet.fly,tickReads,Mirror209.round]

theorem heldHere (n : ℕ) : stays (flight n) := by
  induction n with
  | zero => rw [atZero]; exact (lone _ offHome).1
  | succ n h =>
    rw [advanceField]
    exact staysMove (staysMove (staysMove h 1) 2) 0

theorem tips (n : ℕ) : ends n (flight (n+1)) := by
  induction n with
  | zero =>
    rw [advanceField,atZero]
    obtain ⟨l,e⟩ := fall (lone initial offHome).2.2 1
    obtain ⟨m,f⟩ := fall l 2
    obtain ⟨q,g⟩ := fall m 0
    refine ⟨peak,_,4,-4*I,?_,?_,highRound.1,q,highRound.2,?_,by norm_num⟩
    · norm_num [peak,site,ahead,height]
    · norm_num [site,behind,height]
    · rw [Mirror209.round,g,f,e,originValue]
      simp only [lower,Prod.mk.injEq]
      norm_num [I_sq,I_mul_I]
      ring_nf
      simp
  | succ n ih =>
    rw [advanceField]
    obtain ⟨u,v,r,s,hu,hv,a,b,x,y,hr⟩ := ih
    obtain ⟨p,h⟩ := rise a 1
    obtain ⟨q,g⟩ := rise p 2
    obtain ⟨t,k⟩ := rise q 0
    obtain ⟨l,e⟩ := fall b 1
    obtain ⟨m,f⟩ := fall l 2
    obtain ⟨w,j⟩ := fall m 0
    refine ⟨_,_, -I*(-I*(-I*r)), -I*(-I*(-I*s)),?_,?_,t,w,?_,?_,by simp [hr]⟩
    · rw [(neighbors _ _).2,(neighbors _ _).2,(neighbors _ _).2]
      omega
    · rw [(neighbors _ _).1,(neighbors _ _).1,(neighbors _ _).1]
      omega
    · rw [Mirror209.round,k,g,h,x]
      simp [upper]
    · rw [Mirror209.round,j,f,e,y]
      simp [lower]
end

end Seeker.Hands213
