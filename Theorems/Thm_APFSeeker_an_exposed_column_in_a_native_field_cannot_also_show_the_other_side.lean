/-
APF Foundation Ledger — private research, Seeker 214
name: APFSeeker_an_exposed_column_in_a_native_field_cannot_also_show_the_other_side
title: A second live site excludes a lower-side answer at a unique leading site when both rows of the first way survive
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, rows 1655 and 1982, Sib 518, Seeker 210 and 213.
statement: A second live site excludes a lower-side answer at a unique leading site when both rows of the first way survive. The original supplied trial and the tested observation are fixed. No general encoding claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_exposed_corner_gives_a_fourth_key_test_at_each_positive_depth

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
theorem noLower {F : JField} {point tail : V3} (ne : tail ≠ point)
    (atTail : openSecondAt tail true F) (tr : Trail 0 F)
    (fixed : ∀ p q, p ≠ site → F p q = zeroJ)
    (top : ∀ p q, height point ≤ height q → q ≠ point → F p q = zeroJ) :
    ¬ openSecondAt point false F := by
  intro b
  obtain ⟨p,b⟩ := b
  have pe : p = site := by
    by_contra e
    simp [fixed p point e,TwoWays.secondOpen,MarkWorld.SideOpen,zeroJ] at b
  subst p
  have live : F site point ≠ zeroJ := by
    intro h
    simp [h,TwoWays.secondOpen,MarkWorld.SideOpen,zeroJ] at b
  have noRim : ¬ rim F := by
    rintro (off|⟨v,w,h,col,higher⟩)
    · exact live (off _ _)
    have e : w = point := by
      by_contra n
      exact h (top _ _ (le_of_not_gt (fun t => live (higher _ _ t))) n)
    subst w
    have hh := col site
    simp only [column,if_true] at hh
    simp [TwoWays.secondOpen,MarkWorld.SideOpen,hh] at b
  obtain ⟨w,s⟩ := atTail
  have other : F w tail ≠ zeroJ := by
    intro h
    simp [h,TwoWays.secondOpen,MarkWorld.SideOpen,zeroJ] at s
  have separate (q : V3) (z : ∀ p v, v ≠ q → F p v = zeroJ) : False := by
    have e : point = q := by by_contra h; exact live (z site _ h)
    exact other (z w tail (by rwa [← e]))
  generalize hz : (0 : Fin 3) = k at tr
  cases tr with
  | side _ a => exact separate _ a.choose_spec.choose_spec.1
  | pair _ p q b J => exact separate q (by intro l m n; simp [onlyAtJ,n])
  | more t => exact noRim (rimMore t)

theorem bothReads {F : JField} (a : openFirstAt site true F) (b : openFirstAt site false F) :
    both (see F) := by
  obtain ⟨u,x⟩ := a
  obtain ⟨v,y⟩ := b
  have h (s : Num4) (ne : s ≠ ⟨0,0,0,0⟩) : toC s ≠ 0 := by
    rintro e
    apply ne
    simp [toC,Prod.ext_iff,Complex.ext_iff] at e
    ext <;> simp [e]
  exact ⟨⟨u,h _ x⟩,⟨v,h _ y⟩⟩
end

end Seeker.Scope214
