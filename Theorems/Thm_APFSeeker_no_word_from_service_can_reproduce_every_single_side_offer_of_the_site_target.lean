/-
APF Foundation Ledger — private research, Seeker 214
name: APFSeeker_no_word_from_service_can_reproduce_every_single_side_offer_of_the_site_target
title: Every reached room differs on a one-address offer from the exact signed site target after a positive flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, rows 1655 and 1982, Sib 518, Seeker 210 and 213.
statement: Every reached room differs on a one-address offer from the exact signed site target after a positive flight. The original supplied trial and the tested observation are fixed. No general encoding claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_an_exposed_column_in_a_native_field_cannot_also_show_the_other_side

set_option autoImplicit false
namespace Seeker.Scope214
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond onlyAtJ)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Orbit101 (room101 laps101)
open Seeker.Coupling (height)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213
open APFSib.MirrorNode
open Complex Matrix
noncomputable section

open APFPaper6.TwoWaysGrid (openAt openFirstAt openSecondAt)

theorem noOffers {F : JField} (r : form 0 F) (n : ℕ) (c d : ℤ) (nd : d ≠ 0) :
    ¬ ∀ (a : Bool) (p : V3) (s : Bool),
      openAt a p s (signed c d (endpoint (n+1))).1.2 ↔ openAt a p s F := by
  let A := (signed c d (endpoint (n+1))).1.2
  intro same
  have eq : see A = mix c d (flight (n+1)) := seesSigned _ _ _
  have st := heldHere (n+1)
  obtain ⟨point,tail,r0,_,ht,hb,extreme,_,x,y,nz⟩ := tips n
  have fixed (p q : V3) (n : p ≠ site) : F p q = zeroJ := by
    have off (v : V3) : A p v = zeroJ := by
      apply (zeroRead _).mp
      change see A p v = _
      rw [eq]; exact siteZero _ _ _ _ _ (st _ _ n)
    have z (s : Bool) : ¬ TwoWays.firstOpen s (F p q) := by
      intro h
      obtain ⟨u,f⟩ := (same true p s).mpr ⟨q,h⟩
      change TwoWays.firstOpen s (A p u) at f
      cases s <;> simp [off,TwoWays.firstOpen,zeroJ] at f
    exact Prod.ext (not_not.mp (z true)) (not_not.mp (z false))
  have top (p q : V3) (h : height point ≤ height q) (n : q ≠ point) : F p q = zeroJ := by
    have off (v : V3) : A v q = zeroJ := by
      apply (zeroRead _).mp
      change see A v q = _
      rw [eq]
      by_cases t : v = site
      · subst v; exact siteZero _ _ _ _ _ (extreme q h n)
      exact siteZero _ _ _ _ _ (st _ _ t)
    have z (s : Bool) : ¬ TwoWays.secondOpen s (F p q) := by
      intro l
      obtain ⟨u,f⟩ := (same false q s).mpr ⟨p,l⟩
      change TwoWays.secondOpen s (A u q) at f
      cases s <;> simp [off,TwoWays.secondOpen,MarkWorld.SideOpen,zeroJ] at f
    have x := z true
    have y := z false
    simp [TwoWays.secondOpen,MarkWorld.SideOpen] at x y
    ext <;> simp [zeroJ,x,y]
  have upper : (see A site point).1.2 ≠ 0 ∧ (see A site point).2.2 ≠ 0 := by
    rw [eq]
    simp [mix,x,spin,signLive,nd]
  have lower : (see A site tail).1.1 ≠ 0 := by
    rw [eq]
    simp [mix,y,spin,signLive,nz,nd]
  have left : openFirstAt site true F := by
    apply (same true site true).mp
    refine ⟨point,?_⟩
    change (A site point).1 ≠ ⟨0,0,0,0⟩
    intro e
    exact upper.1 (by simp [see,toC,e])
  have right : openFirstAt site false F := by
    apply (same true site false).mp
    refine ⟨point,?_⟩
    change (A site point).2 ≠ ⟨0,0,0,0⟩
    intro e
    exact upper.2 (by simp [see,toC,e])
  have lowAt : openSecondAt tail true F := by
    apply (same false tail true).mp
    refine ⟨site,Or.inl ?_⟩
    simpa [see,toC,MarkWorld.SideOpen,Complex.ext_iff,or_iff_not_imp_left] using lower
  have a : stays (see F) := fun p q e => (zeroRead _).mpr (fixed p q e)
  have ne : tail ≠ point := by intro h; subst tail; omega
  apply noLower ne lowAt (Mirror209.firstOpen r a (bothReads left right)) fixed top
  apply (same false point false).mp
  refine ⟨site,Or.inr ?_⟩
  simpa [see,toC,MarkWorld.SideOpen,Complex.ext_iff,or_iff_not_imp_left] using upper.2
end

end Seeker.Scope214
