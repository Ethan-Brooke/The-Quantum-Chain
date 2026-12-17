/-
APF Foundation Ledger — private research, Seeker 209
name: APFSeeker_a_mixed_mirror_step_cannot_precede_or_follow_the_served_fields_round
title: No original continuation from the served joint delivers the mixed site action alone or on either side of the free round
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 510, Builder 760, Seeker 102 and 138. The original APFOne fragment semantics.
statement: No original continuation from the served joint delivers the mixed site action alone or on either side of the free round. Scope is the specified raw field and the original word grammar.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_count_sign_and_third_map_on_the_served_pair_supply_both_live_edges

set_option autoImplicit false

namespace Seeker.Mirror209

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open Seeker.Coupling (height neighbors)

open APFOne.WeylStep APFOne.DiracWalk
open APFOne.TicksBeforePair (site)
open Complex (I)
noncomputable section

theorem highRound : high (round initial) peak ∧
    round initial site peak = ((4,0),(4*I,0)) := by
  obtain ⟨_,h,_⟩ := lone initial offHome
  obtain ⟨a,u⟩ := rise h 1
  obtain ⟨b,v⟩ := rise a 2
  obtain ⟨c,w⟩ := rise b 0
  refine ⟨c,?_⟩
  rw [round,peak,w,v,u,originValue]
  simp [upper]
  ring_nf
  rw [Complex.I_sq]
  norm_num

theorem highAfter (c d : ℂ) :
    high (mix c d (round initial)) peak ∧
    mix c d (round initial) site peak = ((4*c,-4*I*d),(4*I*c,4*d)) := by
  refine ⟨fun v h n => siteZero c d _ _ _ (highRound.1 v h n),?_⟩
  have sign : signAt peak = -1 := by norm_num [peak,ahead,signAt,height,site]
  ext <;> simp [mix,spin,highRound.2,sign] <;> ring_nf
  rw [Complex.I_sq]
  ring

theorem noAfter {F : JField} {k : Fin 3} (h : form k F)
    (c d : ℂ) (hc : c ≠ 0) (hd : d ≠ 0) : see F ≠ mix c d (round initial) := by
  intro eq
  have held : stays (round initial) :=
    staysMove (staysMove (staysMove (lone initial offHome).1 1) 2) 0
  have a : stays (mix c d (round initial)) := fun p q ne => siteZero c d _ _ _ (held p q ne)
  obtain ⟨u,v⟩ := highAfter c d
  have x : (mix c d (round initial) site peak).1.1 ≠ 0 := by rw [v]; simp [hc]
  have y : (mix c d (round initial) site peak).1.2 ≠ 0 := by rw [v]; simp [hd]
  apply cannot a u x y (must h a _ eq)
  exact ⟨⟨peak,fun e => x (congrArg Prod.fst e)⟩,
    ⟨peak,by rw [v]; simp [Prod.ext_iff,hd]⟩⟩

theorem noSite {F : JField} {k : Fin 3} (h : form k F)
    (c d : ℂ) (hc : c ≠ 0) (hd : d ≠ 0) : see F ≠ mix c d initial := by
  intro eq
  obtain ⟨a,z,r,x,y,_⟩ := mixture c d hc hd
  exact cannot a z x y (must h a r eq)

theorem noBefore {F : JField} (h : form 0 F)
    (c d : ℂ) (hc : c ≠ 0) (hd : d ≠ 0) : see F ≠ round (mix c d initial) := by
  intro eq
  obtain ⟨a,z,r,x,y,t⟩ := mixture c d hc hd
  have st := staysMove (staysMove (staysMove a 1) 2) 0
  have br := bothMove (bothMove (bothMove r 1) 2) 0
  obtain ⟨e1,w1⟩ := carry t 1
  obtain ⟨e2,w2⟩ := carry e1 2
  have w3 := (carry e2 0).2
  have p0 := must h st br eq
  have p2 := undo (k := 2) w3 p0
  have p1 := undo (k := 1) w2 p2
  exact cannot a z x y (undo (k := 0) w1 p1)
end

end Seeker.Mirror209
