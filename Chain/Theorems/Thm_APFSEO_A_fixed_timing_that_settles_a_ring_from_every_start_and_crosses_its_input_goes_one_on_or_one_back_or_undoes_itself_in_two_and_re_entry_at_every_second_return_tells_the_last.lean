/-
name: APFSEO_A_fixed_timing_that_settles_a_ring_from_every_start_and_crosses_its_input_goes_one_on_or_one_back_or_undoes_itself_in_two_and_re_entry_at_every_second_return_tells_the_last
title: A fixed timing that settles a ring from every start and crosses its input goes one on or one back or undoes itself in two, and re-entry at every second return tells the last
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can re-entry distinguish an occupant's own motion from intervention?" (Closet apf-seo/mobius-own-motion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. gate_symmetry, wave_symmetry, four: the exchange of gates that the ring does not notice.
 2. three_cases: and no fourth.
 3. second_iff, retrace_example: the test of the third mark at each second return, and a timing that fails it.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheRingsOwnSymmetryAndTheThreeKindsOfTiming
import Theorems.Thm_APFSEO_With_the_input_crossed_again_before_the_ring_has_settled_two_timings_of_eleven_crossings_and_twenty_nine_rounds_end_one_quarter_turn_on_and_one_quarter_turn_back
import Definitions.Def_APFSEO_ARingCrossedAfterGivenNumbersOfRoundsAndTheFirstTimeItIsSettledAgain

set_option autoImplicit false

namespace OwnMotion

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open APFSib.Basement (ReEnters)

theorem gate_symmetry (a : Bool) (x : Gates) :
    eightStep a (swapG x) = swapG (eightStep a x) := by
  funext i
  fin_cases i <;> first | rfl | simp [swapG,eightStep,nor2,Bool.or_comm]

theorem wave_symmetry (ds : List ℕ) (z : St) :
    cycleAt ds (twin z) = twin (cycleAt ds z) := by
  have h (n : ℕ) (u : St) : pulse n (twin u) = twin (pulse n u) := by
    refine Prod.ext ?_ ?_
    · rfl
    change settle eightStep (!u.1) n (swapG u.2) = swapG (settle eightStep (!u.1) n u.2)
    induction n with
    | zero => rfl
    | succ n ih => rw [settle,ih,gate_symmetry]; rfl
  unfold cycleAt
  induction ds generalizing z with
  | nil => rfl
  | cons n ns ih => rw [follow,follow,h,ih]

theorem four (z : St) (hz : held z) : z = z0 ∨ z = z1 ∨ z = z2 ∨ z = z3 := by
  obtain ⟨a,s⟩ := z
  have hs : eightStep a s = s := hz
  rcases SettledByTwoOutputs.a_settled_state_is_one_of_four a s hs with
    ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide

/-- No preservation of phase or commutation with the knock is assumed. -/
theorem three_cases (ds : List ℕ) (h : Returns ds) :
    Forward (cycleAt ds) ∨ Backward (cycleAt ds) ∨ Retraces (cycleAt ds) := by
  have a : cycleAt ds z0 = z1 ∨ cycleAt ds z0 = z3 := by
    obtain ⟨e,b⟩ := h z0 (by decide)
    rcases four _ e with u|u|u|u
    · rw [u] at b; contradiction
    · exact Or.inl u
    · rw [u] at b; contradiction
    · exact Or.inr u
  have b : cycleAt ds z1 = z2 ∨ cycleAt ds z1 = z0 := by
    obtain ⟨e,c⟩ := h z1 (by decide)
    rcases four _ e with u|u|u|u
    · exact Or.inr u
    · rw [u] at c; contradiction
    · exact Or.inl u
    · rw [u] at c; contradiction
  have c : cycleAt ds z2 = twin (cycleAt ds z0) := by
    rw [show z2 = twin z0 by decide,wave_symmetry]
  have d : cycleAt ds z3 = twin (cycleAt ds z1) := by
    rw [show z3 = twin z1 by decide,wave_symmetry]
  rcases a with a|a <;> rcases b with b|b <;> rw [a] at c <;> rw [b] at d
  · left
    intro z hz
    rcases four z hz with rfl|rfl|rfl|rfl <;> simp only [a,b,c,d] <;> decide
  · right; right
    rw [show twin z1 = z3 by decide] at c
    rw [show twin z0 = z2 by decide] at d
    intro z hz
    rcases four z hz with rfl|rfl|rfl|rfl <;> simp only [a,b,c,d]
  · right; right
    rw [show twin z3 = z1 by decide] at c
    rw [show twin z2 = z0 by decide] at d
    intro z hz
    rcases four z hz with rfl|rfl|rfl|rfl <;> simp only [a,b,c,d]
  · right; left
    intro z hz
    rcases four z hz with rfl|rfl|rfl|rfl <;> simp only [a,b,c,d] <;> decide

theorem second_iff (ds : List ℕ) (h : Returns ds) :
    (∃ z, held z ∧ secondWave (cycleAt ds) z) ↔
    Forward (cycleAt ds) ∨ Backward (cycleAt ds) := by
  constructor
  · rintro ⟨z,hz,r⟩
    rcases three_cases ds h with a|a|a
    · exact Or.inl a
    · exact Or.inr a
    have e : (cycleAt ds (cycleAt ds z)).2 3 =
        value (Form.cross (normal (z.2 3))) := r 0
    rw [a z hz] at e
    cases b : z.2 3 <;> rw [b] at e <;> contradiction
  · intro law
    have crosses (z : St) (hz : held z) :
        (cycleAt ds (cycleAt ds z)).2 3 = !(z.2 3) := by
      have hn := (h z hz).1
      rcases law with f|f <;> rw [f _ hn,f _ hz] <;>
        rcases four z hz with rfl|rfl|rfl|rfl <;> decide
    have live (n : ℕ) : held ((cycleAt ds)^[n] z0) := by
      induction n with
      | zero => exact (by decide : held z0)
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (h _ ih).1
    refine ⟨z0,by decide,?_⟩
    intro n
    change ((cycleAt ds)^[2*(n+1)] z0).2 3 =
      value (Form.cross (normal (((cycleAt ds)^[2*n] z0).2 3)))
    rw [show 2*(n+1) = 2+2*n by omega,Function.iterate_add_apply]
    change (cycleAt ds (cycleAt ds ((cycleAt ds)^[2*n] z0))).2 3 = _
    rw [crosses _ (live _)]
    cases ((cycleAt ds)^[2*n] z0).2 3 <;> rfl

/-- This one fixed schedule settles and crosses at the boundary on all
    four inputs but effective motion retraces. It can settle earlier inside. -/
theorem retrace_example :
    Returns [1,2,1,1,5] ∧ Retraces (cycleAt [1,2,1,1,5]) := by
  constructor <;> intro z hz <;> rcases four z hz with rfl|rfl|rfl|rfl <;> decide +kernel

end OwnMotion
