/-
name: APFSEO_Two_rings_that_each_finish_one_crossing_keep_their_relative_phase_whatever_their_delays_and_a_common_timing_keeps_it_exactly_when_it_is_not_its_own_undoing
title: Two rings that each finish one crossing keep their relative phase whatever their delays, and a common timing keeps it exactly when it is not its own undoing
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can re-entry distinguish an occupant's own motion from intervention?" (Closet apf-seo/mobius-own-motion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. pair_knock, pair_completion: one crossing each, any delays.
 2. preserve_iff, common_alone_can_fail, matched_waves: a timing shared by both keeps it exactly when the third mark re-enters at every second return.
 3. no_endpoint_test: the start and the end do not tell one crossing from other timings.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TwoRingsOutputsSideBySideAndATimingThatKeepsTheirRelativePhase
import Theorems.Thm_APFSEO_After_a_paid_service_one_free_wire_brings_the_two_rings_on_together_and_another_turns_the_second_back_with_the_same_crossings_the_same_whole_bill_and_the_task_kept
import Theorems.Thm_APFSEO_A_fixed_timing_that_settles_a_ring_from_every_start_and_crosses_its_input_goes_one_on_or_one_back_or_undoes_itself_in_two_and_re_entry_at_every_second_return_tells_the_last
import Definitions.Def_APFSEO_TheStepThatTakesOneRingOnAndTheOtherBackAndTheTwoTimedWires
import Definitions.Def_APFSEO_TheRingsOwnSymmetryAndTheThreeKindsOfTiming

set_option autoImplicit false

namespace OwnMotion

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open ReentryStudy RawRotation

open APFSib.Basement (ReEnters)

theorem pair_knock (x y : St) (hx : held x) (hy : held y) :
    pair (knock x) (knock y) = advance (pair x y) := by
  obtain ⟨_,a,b⟩ := a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter x hx
  obtain ⟨_,c,d⟩ := a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter y hy
  funext ⟨i,k⟩
  fin_cases i <;> cases k <;>
    simp [pair,advance,APFSib.MobiusOccupant.ContextHoldReach.cknock,a,b,c,d]

/-- The two update traces need not have the same delays or update masks. -/
theorem pair_completion (x y : St) (hx : held x) (hy : held y)
    (k l : ℕ) (u v : Gates)
    (a : Run (!x.1) x.2 k u) (b : Run (!y.1) y.2 l v)
    (c : eightStep (!x.1) u = u) (d : eightStep (!y.1) v = v) :
    k = 4 ∧ l = 4 ∧ pair (!x.1,u) (!y.1,v) = advance (pair x y) ∧
    relative (pair (!x.1,u) (!y.1,v)) = relative (pair x y) := by
  obtain ⟨f,g⟩ := (complete x hx k u).mp ⟨a,c⟩
  obtain ⟨j,m⟩ := (complete y hy l v).mp ⟨b,d⟩
  rw [g,m,pair_knock x y hx hy]
  exact ⟨f,j,rfl,co_rotate _ 1⟩

theorem preserve_iff (ds : List ℕ) (h : Returns ds) :
    PreservesPhase ds ↔ ∃ z, held z ∧ secondWave (cycleAt ds) z := by
  rw [second_iff ds h]
  constructor
  · intro q
    rcases three_cases ds h with f|f|f
    · exact Or.inl f
    · exact Or.inr f
    have h0 : held z0 := by decide
    obtain ⟨a,b⟩ := h z0 h0
    have d := q z0 (cycleAt ds z0) h0 a
    rw [f z0 h0] at d
    have e := congrFun d (0,false)
    rcases four _ a with r|r|r|r <;> rw [r] at b e
    · contradiction
    · exact absurd e (by decide)
    · contradiction
    · exact absurd e (by decide)
  · intro dir x y hx hy
    rcases dir with f|f
    · rw [f _ hx,f _ hy,pair_knock _ _ hx hy]
      exact co_rotate _ 1
    · have live {u : St} (e : held u) := (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter u e).1
      rw [f _ hx,f _ hy,pair_knock _ _ (live (live hx)) (live (live hy)),
        pair_knock _ _ (live hx) (live hy),pair_knock x y hx hy]
      exact co_rotate _ 3

theorem common_alone_can_fail :
    Returns [1,2,1,1,5] ∧ ¬ PreservesPhase [1,2,1,1,5] := by
  refine ⟨retrace_example.1,?_⟩
  intro h
  obtain ⟨z,hz,r⟩ := (preserve_iff _ retrace_example.1).mp h
  have e : (cycleAt [1,2,1,1,5] (cycleAt [1,2,1,1,5] z)).2 3 =
       value (Form.cross (normal (z.2 3))) := r 0
  rw [retrace_example.2 z hz] at e
  cases b : z.2 3 <;> rw [b] at e <;> contradiction

theorem matched_waves (back : Bool) :
    Returns (times back) ∧ PreservesPhase (times back) ∧
    ∃ z, held z ∧ secondWave (cycleAt (times back)) z := by
  have ready {u : St} (hu : held u) := (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter u hu).1
  have h : Returns (times back) := by
    intro z hz
    unfold cycleAt times
    cases back
    · change held (follow z straight) ∧ (follow z straight).1 = _
      rw [(matched_forward z hz).2]
      exact ⟨ready hz,rfl⟩
    · change held (follow z reverseTiming) ∧ (follow z reverseTiming).1 = _
      rw [(matched_reverse z hz).2]
      exact ⟨ready (ready (ready hz)), by simp [knock]⟩
  have r := (second_iff _ h).mpr (by
    cases back
    · exact Or.inl (fun z hz => (matched_forward z hz).2)
    · exact Or.inr (fun z hz => (matched_reverse z hz).2))
  exact ⟨h,(preserve_iff _ h).mpr r,r⟩

/-- No test of the complete start and end states can tell a single uninterrupted
    crossing from every other first-return schedule. -/
theorem no_endpoint_test :
    ¬ ∃ judge : St → St → Bool, ∀ z, held z → ∀ ds : List ℕ, firstReturn z ds →
      (judge z (follow z ds) = true ↔ ds.length = 1) := by
  rintro ⟨judge,h⟩
  have h0 : held z0 := by decide
  have p := (h z0 h0 [4] (by decide)).mpr rfl
  have q := h z0 h0 straight (matched_forward z0 h0).1
  rw [(matched_forward z0 h0).2] at q
  exact absurd (q.mp p) (by decide)

end OwnMotion
