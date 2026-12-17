/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_keeping_one_scaled_row_away_from_home_fixes_its_lower_entry_at_home
title: On the original six tick sample agreement on one row away from home fixes its lower value at home up to the same gain
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: On the original six tick sample agreement on one row away from home fixes its lower value at home up to the same gain. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_reached_second_way_is_a_sequence_of_ticks_from_a_single_column
import Theorems.Thm_APFSeeker_a_second_way_with_two_live_positions_has_a_one_sided_leading_edge
import Theorems.Thm_APFSeeker_the_anchored_cubic_knock_first_reaches_a_live_site_on_the_second_round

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

theorem hom (k : Fin 3) (d : ℂ) (X : Wave) :
    compareRow d (move k X) = move k (compareRow d X) := by
  funext p q
  simp only [compareRow,move,cTick,cRelay,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  apply Prod.ext <;> apply Prod.ext <;> dsimp <;> ring

theorem refRound (d : ℂ) :
    compareRow d (flight 2) = Mirror209.round (compareRow d (flight 1)) := by
  rw [show flight 2 = Mirror209.round (flight 1) from advanceField 1]
  unfold Mirror209.round
  rw [hom,hom,hom]

theorem spread {X : Wave} {d : ℂ} (n : d ≠ 0)
    (h : ∀ q, q ≠ site → X site q = compareRow d (flight 2) site q) :
    wide 12 X := by
  obtain ⟨p,q,r,s,a,b,_,_,x,y,t⟩ := tips 1
  norm_num at a b
  have i : p ≠ site := by intro e; subst p; norm_num [height,site] at a
  have j : q ≠ site := by intro e; subst q; norm_num [height,site] at b
  refine ⟨p,q,by omega,?_,?_⟩
  · rw [h p i,compareRow,x]
    exact smul_ne_zero n (by norm_num [Prod.ext_iff])
  · rw [h q j,compareRow,y]
    exact smul_ne_zero n (by simp [Prod.ext_iff,t])

theorem anchor {F : JField} {d : ℂ} (n : d ≠ 0) (s : Seeded 0 F) (p : stays (see F))
    (h : ∀ q, q ≠ site → see F site q = compareRow d (flight 2) site q) :
    (see F site site).2.2 = (compareRow d (flight 2) site site).2.2 := by
  obtain ⟨G,t,l,rimG⟩ := beforeRound s p (spread n h)
  rw [t,refRound] at h ⊢
  have same : above site (Mirror209.round (see G)) (Mirror209.round (compareRow d (flight 1))) :=
    fun q _ ne => h q ne
  unfold Mirror209.round at same
  obtain ⟨a,r⟩ := backAbove same
  obtain ⟨b,u⟩ := backAbove a
  obtain ⟨c,v⟩ := backAbove b
  have one : high (flight 1) peak ∧ flight 1 site peak = ((4,0),(4*I,0)) := by
    rw [show flight 1 = Mirror209.round initial by rw [advanceField,atZero]]
    exact highRound
  have hy : high (see G) peak := by
    intro q k ne
    have e : see G site q = compareRow d (flight 1) site q := c q k ne
    simp [e,compareRow,one.1 q k ne]
  have z : (see G site peak).2.2 = 0 := exposed l hy rimG
  apply r
  apply u
  apply v
  change (see G site peak).2.2 = (compareRow d (flight 1) site peak).2.2
  simp [z,compareRow,one.2]

theorem oneRow {F : JField} {d : ℂ} (n : d ≠ 0) (s : Seeded 0 F)
    (h : ∀ q, q ≠ site → (see F site q).1 = d • (flight 2 site q).1) :
    (see F site site).1.2 = d * (-16) := by
  have stay : stays (see (twinRaw F)) := by
    intro p q ne
    simp [see,twinRaw,ne,zeroJ,toC]
  have eq : ∀ q, q ≠ site → see (twinRaw F) site q = compareRow d (flight 2) site q := by
    intro q ne
    have a := h q ne
    simp only [see,twinRaw,if_true,compareRow] at a ⊢
    exact Prod.ext a a
  have r := anchor n (projectStep s) stay eq
  simpa [see,twinRaw,compareRow,homeTwo] using r

end

end Seeker.Mark216
