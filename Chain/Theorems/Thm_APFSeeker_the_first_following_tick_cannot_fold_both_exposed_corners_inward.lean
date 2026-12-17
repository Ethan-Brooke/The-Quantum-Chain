/-
APF Foundation Ledger — private research, Seeker 213
name: APFSeeker_the_first_following_tick_cannot_fold_both_exposed_corners_inward
title: The signs on the shortest flight forbid simultaneous retreat at both ends, and longer flights already have enough separation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Builder 757 and 760, Sib 510, Seeker 209 and 212.
statement: The signs on the shortest flight forbid simultaneous retreat at both ends, and longer flights already have enough separation. All physical claims concern the given original service and the specified field reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_nonzero_site_coefficient_lights_a_forbidden_component_at_the_leading_corner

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

theorem firstWidth {X : Wave} (h : ends 0 X)
    (c d : ℂ) (hd : d ≠ 0) : wide 6 (move 1 (mix c d X)) := by
  obtain ⟨u,v,r,s,hu,hv,f,g,x,y,t⟩ := h
  norm_num at hu hv
  have su : signAt u = -1 := by norm_num [signAt,hu]
  have sv : signAt v = 1 := by norm_num [signAt,hv]
  have hi : high (mix c d X) u := fun p i ne => siteZero c d _ _ _ (f p i ne)
  have lo : low (mix c d X) v := fun p i ne => siteZero c d _ _ _ (g p i ne)
  have hl : (mix c d X site u).1 ≠ 0 := by simp [mix,x,spin,su,hd,Prod.ext_iff]
  have ll : (mix c d X site v).1 ≠ 0 := by simp [mix,y,spin,sv,hd,t,Prod.ext_iff]
  by_cases z : c + d = 0
  · have ne : d - c ≠ 0 := by
      intro e
      apply hd
      linear_combination (z + e) / 2
    obtain ⟨p,b,_,l⟩ := sends _ _ 1 hl
    refine ⟨p,behind 1 v,by rw [(neighbors _ _).1]; omega,l,?_⟩
    rw [(fall lo 1).2]
    intro q
    have w := congrArg Prod.snd q
    apply mul_ne_zero (mul_ne_zero I_ne_zero ne) t
    simp [lower,mix,y,spin,sv] at w
    linear_combination w
  · obtain ⟨p,_,b,l⟩ := sends _ _ 1 ll
    refine ⟨ahead 1 u,p,by rw [(neighbors _ _).2]; omega,?_,l⟩
    rw [(rise hi 1).2]
    intro q
    have w := congrArg Prod.fst q
    simp [upper,mix,x,spin,su] at w
    apply z
    linear_combination w/4 + d*I_sq

theorem width {n : ℕ} {X : Wave} (h : ends n X) (a : stays X)
    (c d : ℂ) (hd : d ≠ 0) : wide 6 (move 1 (mix c d X)) := by
  cases n with
  | zero => exact firstWidth h c d hd
  | succ k =>
    obtain ⟨p,q,b,g,e⟩ := shrink (blocked h a c d hd).2.2.1 1
    exact ⟨p,q,by omega,g,e⟩
end

end Seeker.Hands213
