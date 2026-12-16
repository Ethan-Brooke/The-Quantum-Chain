/-
APF Foundation Ledger — private research, Seeker 213
name: APFSeeker_the_nonzero_site_coefficient_lights_a_forbidden_component_at_the_leading_corner
title: Both extreme sites survive a nonzero exchange and the exposed upper corner acquires a forbidden lower entry
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Builder 757 and 760, Sib 510, Seeker 209 and 212.
statement: Both extreme sites survive a nonzero exchange and the exposed upper corner acquires a forbidden lower entry. All physical claims concern the given original service and the specified field reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_free_round_has_a_live_first_row_at_both_extreme_places
import Theorems.Thm_APFSeeker_a_tick_can_reduce_the_separation_of_two_live_arrivals_by_at_most_two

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

theorem signLive (p : V3) : signAt p ≠ 0 := by
  unfold signAt
  split <;> norm_num

theorem blocked {n : ℕ} {X : Wave} (h : ends n X) (a : stays X)
    (c d : ℂ) (hd : d ≠ 0) :
    stays (mix c d X) ∧ both (mix c d X) ∧ wide (6*((n:ℤ)+1)) (mix c d X) ∧
    ∀ k, ¬ possible k (mix c d X) := by
  obtain ⟨u,v,r,s,hu,hv,f,g,x,y,t⟩ := h
  have st : stays (mix c d X) := fun p q ne => siteZero c d _ p q (a p q ne)
  have hi : high (mix c d X) u := fun p i ne => siteZero c d _ _ _ (f p i ne)
  have i : (mix c d X site u).1.2 ≠ 0 := by simp [mix,x,spin,signLive,hd]
  have j : (mix c d X site u).2.2 ≠ 0 := by simp [mix,x,spin,signLive,hd]
  have l : (mix c d X site v).1.1 ≠ 0 := by simp [mix,y,spin,signLive,hd,t]
  have w : wide (6*((n:ℤ)+1)) (mix c d X) :=
    ⟨u,v,by omega,fun e => i (congrArg Prod.snd e),fun e => l (congrArg Prod.fst e)⟩
  refine ⟨st,⟨⟨u,fun e => i (congrArg Prod.snd e)⟩,⟨u,fun e => j (congrArg Prod.snd e)⟩⟩,w,?_⟩
  exact fun _ p => j (forcedFront st hi (distinctSites w (by omega)) p)
end

end Seeker.Hands213
