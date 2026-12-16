/-
APF Foundation Ledger — private research, Seeker 210
name: APFSeeker_the_one_way_tests_exclude_every_three_key_representative_of_the_postflight_mixture
title: Single way tests exclude every three-key representative of the site action after the round
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209. Original APFOne fragment semantics.
statement: Single way tests exclude every three-key representative of the site action after the round. Scope is the original spent union on the indicated rooms and the separately priced tests.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_new_address_tests_the_same_side_at_home_or_the_missing_side_at_the_corner

set_option autoImplicit false
namespace Seeker.Profile210
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madePairF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.CornerScalar (field joint num)
open APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
noncomputable section

open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Coupling (height)
open APFPaper6.TwoWaysGrid (openAt openFirstAt openSecondAt)

theorem missingTop {F : JField} (k : Fin 3) (r : narrow k F)
    (fixed : ∀ p q, p ≠ site → F p q = zeroJ)
    (l : openFirstAt site false F)
    (top : ∀ p q, height peak ≤ height q → q ≠ peak → F p q = zeroJ) :
    ¬ openSecondAt peak false F := by
  obtain ⟨u,a⟩ := l
  intro b
  obtain ⟨p,b⟩ := b
  have pe : p = site := by
    by_contra e
    simp [fixed p peak e,TwoWays.secondOpen,MarkWorld.SideOpen,zeroJ] at b
  subst p
  have live : F site peak ≠ zeroJ := by
    intro h
    simp [h,TwoWays.secondOpen,MarkWorld.SideOpen,zeroJ] at b
  have notAt : peak ≠ site := by decide
  have noRim : ¬ rim F := by
    rintro (off|⟨v,w,h,col,higher⟩)
    · exact live (off _ _)
    have e : w = peak := by
      by_contra n
      exact h (top _ _ (le_of_not_gt (fun t => live (higher _ _ t))) n)
    subst w
    have hh := col site
    simp only [column,if_true] at hh
    simp [TwoWays.secondOpen,MarkWorld.SideOpen,hh] at b
  rcases r with (off|⟨v,w,h,col,_⟩)|r
  · exact live (congrArg swapJ (off peak site))
  · have e : w = site := by
      by_contra n
      exact h (by simp [Mirror209.flip,fixed w v n,swapJ,zeroJ])
    subst w
    have hh := col u
    simp [column,Mirror209.flip,swapJ] at hh
    exact a (by ext <;> simp [hh])
  cases r with
  | seed k v J =>
    by_cases e : site = v ∧ peak = v
    · exact notAt (e.2.trans e.1.symm)
    exact live (by simp [onlyAtJ,e])
  | more t => exact noRim (rimMore (wider t))

theorem topTest {F : JField} (r : narrow 0 F) (c d : ℤ) (nd : d ≠ 0) :
    ¬ ∀ (a : Bool) (p : V3) (s : Bool),
      openAt a p s (signed c d (move91 served)).1.2 ↔ openAt a p s F := by
  let A := (signed c d (move91 served)).1.2
  intro same
  have eq : see A = mix c d (round initial) := (target c d).2.1
  have st : stays (round initial) :=
    staysMove (staysMove (staysMove (lone initial offHome).1 1) 2) 0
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
  have top (p q : V3) (h : height peak ≤ height q) (n : q ≠ peak) : F p q = zeroJ := by
    have off (v : V3) : A v q = zeroJ := by
      apply (zeroRead _).mp
      change see A v q = _
      rw [eq]
      by_cases t : v = site
      · subst v; exact (highAfter _ _).1 q h n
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
  have u : (see A site peak).2.2 ≠ 0 := by rw [eq,(highAfter _ _).2]; simp [nd]
  have l : openFirstAt site false F := by
    apply (same true site false).mp
    refine ⟨peak,?_⟩
    change (A site peak).2 ≠ ⟨0,0,0,0⟩
    intro h
    exact u (by simp [see,toC,h])
  apply missingTop _ r fixed l top
  apply (same false peak false).mp
  exact (runOne _ _).mp (edgeTest c d nd).1
end

end Seeker.Profile210
