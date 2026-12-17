/-
APF Foundation Ledger — private research, Seeker 213
name: APFSeeker_the_original_service_has_both_mirror_modes_and_excludes_the_exact_mass_insertion_at_every_cut
title: Same start, complete family, whole three-key word, two mode propagation, unique free fit and obstruction even with extra addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Builder 757 and 760, Sib 510, Seeker 209 and 212.
statement: Same start, complete family, whole three-key word, two mode propagation, unique free fit and obstruction even with extra addresses. All physical claims concern the given original service and the specified field reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_third_axis_resolves_the_two_hands_in_opposite_directions_after_every_positive_flight
import Theorems.Thm_APFSeeker_no_native_word_can_supply_the_exact_mixed_field_at_any_positive_round_or_hide_it_by_one_free_round
import Theorems.Thm_APFSeeker_the_joint_field_turn_and_actual_round_are_the_ones_read_by_the_two_modes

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

open APFOne.OccupiedFlight APFOne.TurnWriter

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (n : ℕ) :
    HeldGrid138.OriginalRun C hr b 0 ∧ Complete C hr b Coupling.trial served ∧
    Complete C hr b (nextFront n) (room101 n served) ∧
    Complete C hr b (nextFront (n+1)) (room101 (n+1) served) ∧
    (room101 n served).1.1 = served.1.1 ∧ (room101 n served).2 = served.2 ∧
    charge (laps101 n) = ∅ ∧
    (∀ u a, let v := reading a (actual u n)
            let w := reading (shifted a) (actual u n)
            v ≠ 0 ∧ w ≠ 0 ∧
            toVec (reading a (actual u (n+1))) = factor • (roundM a *ᵥ toVec v) ∧
            toVec (reading (shifted a) (actual u (n+1))) =
              factor • (roundM (reflected a) *ᵥ toVec w)) ∧
    (∀ u c d, (∀ a, reading a (cRound (turnAt c d (actual u n))) =
      reading a (actual u (n+1))) ↔ c = 1 ∧ d = 0) ∧
    (∀ (w : Word Fr gTwo gTwo) (z : Room),
      Executes step (Coupling.trial.append w) (launch b) z →
      ∀ c d : ℂ, d ≠ 0 → (n ≠ 0 ∨ c ≠ 0 ∨ charge (Coupling.trial.append w) = keys) →
        see z.1.2 ≠ mix c d (flight n) ∧
        see z.1.2 ≠ Mirror209.round (mix c d (flight n)) ∧
        see z.1.2 ≠ mix c d (Mirror209.round (flight n))) := by
  obtain ⟨m,l,s,r,t,f⟩ := intact C hc hr b n
  exact ⟨m,l,s,(intact C hc hr b (n+1)).2.2.1,r,t,f,
    fun u a => ⟨carried a u n,carried (shifted a) u n,bothHands a u n⟩,
    fun u c d => uniqueFit u n c d,fromLaunch C hc hr b n⟩

theorem onFront (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : ℕ) :
    let n := index k
    let a : Momentum := (0,0,(Real.pi : ℂ)/(4*n))
    let v := reading a (actual true n)
    let w := reading (shifted a) (actual true n)
    Complete C hr b (nextFront n) (land k) ∧ entry k (land k) = 0 ∧
    signal k ≠ 0 ∧ v.1*w.2 - v.2*w.1 ≠ 0 ∧
    (∀ (f g : ℂ → C2), f 0 = 0 → g 0 = 0 →
      let x := actual true n (station k)
      ¬ ((f x.1 = v ∧ g x.2 = w) ∨ (f x.1 = w ∧ g x.2 = v))) ∧
    ∀ u μ, (∀ t, reading t (cRound (turnAt (Real.cos μ) (Real.sin μ) (actual u n))) =
      reading t (actual u (n+1))) ↔ Real.cos μ = 1 ∧ Real.sin μ = 0 := by
  exact ⟨(intact C hc hr b _).2.2.1,dark k,(opposite k).2.2,
    apart _ (by unfold index; omega),
    fun f g x y => noCellSplit _ f g x y _ _,fun u μ => angleFit u _ μ⟩
end

end Seeker.Hands213
