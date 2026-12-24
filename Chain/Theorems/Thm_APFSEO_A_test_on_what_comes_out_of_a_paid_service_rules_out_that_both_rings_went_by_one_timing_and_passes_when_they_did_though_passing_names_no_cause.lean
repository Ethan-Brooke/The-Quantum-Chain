/-
name: APFSEO_A_test_on_what_comes_out_of_a_paid_service_rules_out_that_both_rings_went_by_one_timing_and_passes_when_they_did_though_passing_names_no_cause
title: A test on what comes out of a paid service rules out that both rings went by one timing, and passes when they did, though passing names no cause
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can re-entry distinguish an occupant's own motion from intervention?" (Closet apf-seo/mobius-own-motion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. independent_cadences: rings with their own waits agree after one crossing each.
 2. shared_positive, shared_exclusion, pair_reads: what one timing can give and what it cannot.
 3. separation: on the two free wires after the service.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_AnOutcomeThatSomeOneTimingGivesOnBothRings
import Theorems.Thm_APFSEO_Two_rings_that_each_finish_one_crossing_keep_their_relative_phase_whatever_their_delays_and_a_common_timing_keeps_it_exactly_when_it_is_not_its_own_undoing
import Definitions.Def_APFSEO_TwoRingsOutputsSideBySideAndATimingThatKeepsTheirRelativePhase

set_option autoImplicit false

namespace OwnMotion

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open RawRotation ReentryStudy WireCheck

open Seeker.Dispatch (Room)

open APFOne Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Meet317

open Seeker.Domain089 Seeker.Price086

/-- Even different constant cadences suffice when comparing one crossing of
    each ring. Event number, rather than laboratory time, is matched. -/
theorem independent_cadences (x y : St) (hx : held x) (hy : held y)
    (d e : ℕ) (pd : 0 < d) (pe : 0 < e)
    (rx : ∃ n, held ((pulse d)^[n+1] x)) (ry : ∃ n, held ((pulse e)^[n+1] y)) :
    pair (pulse d x) (pulse e y) = advance (pair x y) ∧
    relative (pair (pulse d x) (pulse e y)) = relative (pair x y) := by
  rw [slow x hx ((return_iff x hx pd).mp rx),slow y hy ((return_iff y hy pe).mp ry),
    pair_knock x y hx hy]
  exact ⟨rfl,co_rotate _ 1⟩

theorem pair_reads (z : Mem) : pair (bank z 0) (bank z 1) = raw z := by
  funext ⟨i,k⟩
  fin_cases i <;> cases k <;> rfl

theorem shared_positive (z : Mem) (a : held (bank z 0)) (b : held (bank z 1)) :
    Shared z (advance (raw z)) := by
  have h := matched_waves false
  refine ⟨straight,h.1,h.2.2,?_⟩
  unfold cycleAt
  rw [(matched_forward _ a).2,(matched_forward _ b).2,pair_knock _ _ a b,pair_reads]

theorem shared_exclusion (z : Mem) (a : held (bank z 0)) (b : held (bank z 1)) :
    ¬ Shared z (mixed (raw z)) := by
  rintro ⟨ds,h,r,m⟩
  have p := (preserve_iff ds h).mpr r _ _ a b
  rw [m,pair_reads] at p
  have q := congrFun p (0,false)
  rw [mixed_relative] at q
  cases e : relative (raw z) (0,false) <;> rw [e] at q <;> contradiction

/-- A positive and a negative test on the two actual admitted runs.
    Exclusion is relative to Shared. A pass cannot identify a cause. -/
theorem separation {C : NNReal} {hr : Respects C} {x s : Room}
    {w : Local} (p : paid C hr x w s) (back : Bool) :
    Timed C hr x s w back ∧
    (Shared s.2 (raw (runAt (trialWire back) s).2) ↔ back = false) := by
  have u := timed_paid p back
  refine ⟨u,?_⟩
  have eq : raw (runAt (trialWire back) s).2 = effect back (raw s.2) := u.2.2.2
  rw [eq]
  have a : held (bank s.2 0) := p.2.2.1.2.2 0
  have b : held (bank s.2 1) := p.2.2.1.2.2 1
  cases back
  · exact iff_of_true (shared_positive _ a b) rfl
  · exact iff_of_false (shared_exclusion _ a b) (by decide)

end OwnMotion
