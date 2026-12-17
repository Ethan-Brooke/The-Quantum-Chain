/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_a_reached_field_agreeing_with_the_six_tick_flight_off_home_has_the_same_lower_home_entry
title: Agreement away from home at the second flight fixes the lower entry of the second row at home in every reachable aligned field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: Agreement away from home at the second flight fixes the lower entry of the second row at home in every reachable aligned field. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_on_undoing_one_tick_the_highest_disagreement_moves_out_and_its_lower_entry_cannot_disappear
import Theorems.Thm_APFSeeker_two_separated_arrivals_force_an_actual_predecessor_in_the_second_way_trail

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

theorem backRound {X : Wave} (h : possible 0 X) (s : stays X) (w : wide 12 X) :
    ∃ Y, X = Mirror209.round Y ∧ possible 0 Y ∧ stays Y ∧ two Y := by
  obtain ⟨A,a,b,c⟩ := predecessor (k := 2) h w (by decide)
  obtain ⟨B,d,e,f⟩ := predecessor (k := 1) b c (by decide)
  obtain ⟨Y,g,i,j⟩ := predecessor (k := 0) e f (by decide)
  rw [d,g] at a
  rw [a] at s
  exact ⟨Y,a,i,backStays (backStays (backStays s)),distinctSites j (by decide)⟩

theorem outside {X : Wave} (h : ∀ q, q ≠ site → X site q = flight 2 site q) :
    wide 12 X ∧ both X := by
  obtain ⟨p,q,r,s,a,b,_,_,x,y,t⟩ := tips 1
  norm_num at a b
  have d : p ≠ site := by intro e; subst p; norm_num [height,site] at a
  have f : q ≠ site := by intro e; subst q; norm_num [height,site] at b
  have v : (X site p).1 ≠ 0 := by rw [h p d,x]; norm_num [Prod.ext_iff]
  have z : (X site p).2 ≠ 0 := by rw [h p d,x]; norm_num [Prod.ext_iff]
  refine ⟨⟨p,q,by omega,v,?_⟩,⟨p,v⟩,⟨p,z⟩⟩
  rw [h q f,y]
  simp [Prod.ext_iff,t]

theorem fixedLower {X : Wave} (s : stays X)
    (h : ∀ q, q ≠ site → X site q = flight 2 site q)
    (e : possible 0 X) : (X site site).2.2 = (flight 2 site site).2.2 := by
  obtain ⟨Y,rfl,p,t,w⟩ := backRound e s (outside h).1
  have same : above site (Mirror209.round Y) (Mirror209.round (flight 1)) := by
    rw [← advanceField]
    exact fun q _ ne => h q ne
  unfold Mirror209.round at same
  obtain ⟨a,r⟩ := backAbove same
  obtain ⟨b,u⟩ := backAbove a
  obtain ⟨c,v⟩ := backAbove b
  have one : high (flight 1) peak ∧ flight 1 site peak = ((4,0),(4*I,0)) := by
    rw [show flight 1 = Mirror209.round initial by rw [advanceField,atZero]]
    exact highRound
  have hy : high Y peak := fun q k ne => (c q k ne).trans (one.1 q k ne)
  have z : (Y site peak).2.2 = 0 := forcedFront t hy w p
  rw [show flight 2 = Mirror209.round (flight 1) from advanceField 1]
  apply r
  apply u
  apply v
  change (Y site peak).2.2 = (flight 1 site peak).2.2
  rw [z,one.2]

theorem fromOriginal {F : JField} (h : form 0 F) (s : stays (see F))
    (q : ∀ v, v ≠ site → see F site v = flight 2 site v) :
    (see F site site).2.2 = (flight 2 site site).2.2 :=
  fixedLower s q (must h s (outside q).2 rfl)

end

end Seeker.Mark216
