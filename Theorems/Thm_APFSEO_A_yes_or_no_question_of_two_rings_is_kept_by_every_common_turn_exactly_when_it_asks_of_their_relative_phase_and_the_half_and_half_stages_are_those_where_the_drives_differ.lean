/-
name: APFSEO_A_yes_or_no_question_of_two_rings_is_kept_by_every_common_turn_exactly_when_it_asks_of_their_relative_phase_and_the_half_and_half_stages_are_those_where_the_drives_differ
title: A yes or no question of two rings is kept by every common turn exactly when it asks of their relative phase, and the half and half stages are those where the drives differ
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What can stay true while the rings keep turning?" (Closet apf-seo/mobius-reentry-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. representative_on_orbit, classification, tie_reading, four_rel: the kept questions.
 2. balanced_rel, balance_iff, balanced_forever: half and half means that the drives differ.
 3. different_futures: two such stages have different ends, so the tie does not tell all.
 4. intervention_changes_tie: a turn of one ring alone changes it.
note: An APF SEO side study. It asks for no change of count. The weights are squared sizes, and no chance is read from them. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSEO_That_a_drive_is_now_drawn_cannot_stay_true_through_a_common_turn_but_that_the_two_drives_agree_can_and_it_is_said_of_no_one_drive_alone
import Definitions.Def_APFSEO_TheTwoDrivesOfAPairAndWhetherTheyAgree

set_option autoImplicit false

set_option linter.unnecessarySeqFocus false

namespace ReentryStudy

open APFPaper1.Continuation APFMark.Inside LawsOfForm

open APFBuilder.OccupantRebuilt APFSib.HeldRingWorld

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open APFPaper1.RecordOccupant APFB06.ByTheTie

open RingExperiment RawRotation WireCheck

open APFSib.Basement MobiusStudy

/-- Rotate to the representative whose reference gates are both blank. -/
theorem representative_on_orbit (o : PairState) :
    ∃ n : ℕ, advance^[n] o = place (relative o) := by
  obtain ⟨n,a,b⟩ := some_common_knocks_bring_a_ring_to_its_first_state o
  refine ⟨n,?_⟩
  change cknock^[n] o = _
  funext ⟨i,t⟩
  fin_cases i
  · cases t
    · exact a
    · exact b
  · have e := (read_against_one_more_ring_the_common_knock_changes_nothing
      (cknock^[n] o)).2.2 a b ((0 : Fin 1), t)
    rw [reading_after_any_common_knocks] at e
    exact e.symm

/-- Classification of unchanged Boolean constraints, with quantification over
    every starting state. It imposes no restriction on which tests may be asked. -/
theorem classification (f : PairState → Bool) (i : Fin 2) :
    (∀ o, HeldOnD driveAt (pin f) {f o} advance i o) ↔
    ∃ F : Rel → Bool, ∀ o, f o = F (relative o) := by
  constructor
  · intro h
    refine ⟨fun q => f (place q),?_⟩
    intro o
    obtain ⟨n,en⟩ := representative_on_orbit o
    have e := (orbit_criterion _ _ _ _).mp (h o) n
    rw [en] at e
    exact e.symm
  · rintro ⟨F,h⟩ o
    rw [orbit_criterion]
    intro n
    rw [h,h o,show relative (advance^[n] o) = relative o from co_rotate o n]

theorem tie_reading (o : PairState) :
    tied o = decide (relative o (0,false) = relative o (0,true)) := by
  obtain ⟨n,en⟩ := representative_on_orbit o
  have h := (orbit_criterion _ _ _ _).mp (runs_together 0 o) n
  rw [en] at h
  rw [← h]
  change decide (true = decide (relative o (0,false) = relative o (0,true))) = _
  simp

theorem four_rel (q : Rel) : q = agree ∨ q = opposed ∨ q = plusQ ∨ q = minusQ := by
  cases a : q (0,false) <;> cases b : q (0,true)
  · left
    funext ⟨i,t⟩
    fin_cases i
    cases t <;> assumption
  · right; right; right
    funext ⟨i,t⟩
    fin_cases i
    cases t <;> assumption
  · right; right; left
    funext ⟨i,t⟩
    fin_cases i
    cases t <;> assumption
  · right; left
    funext ⟨i,t⟩
    fin_cases i
    cases t <;> assumption

theorem balanced_rel (q : Rel) :
    Balanced (representative q) ↔ q (0,false) ≠ q (0,true) := by
  rcases four_rel q with rfl|rfl|rfl|rfl
  · rw [phases_at_four.1]
    norm_num [Balanced,ket0,agree]
  · rw [phases_at_four.2.1]
    norm_num [Balanced,ket1,opposed]
  · exact iff_of_true both_balanced.1 (by decide)
  · exact iff_of_true both_balanced.2 (by decide)

/-- In the previously fixed complex decoding, the exact criterion for
    a balanced state is disagreement of the two drives. -/
theorem balance_iff (o : PairState) :
    Balanced (representative (relative o)) ↔ tied o = false := by
  rw [balanced_rel,tie_reading]
  simp

theorem balanced_forever (o : PairState) (e : tied o = false) (n : ℕ) :
    Balanced (representative (relative (advance^[n] o))) ∧
    HeldOnD driveAt (pin tied) {false} advance 0 (advance^[n] o) ∧
    HeldOnD driveAt (pin tied) {false} advance 1 (advance^[n] o) := by
  have h := ((orbit_criterion _ _ _ _).mp (runs_together 0 o) n).trans e
  refine ⟨(balance_iff _).mpr h,?_⟩
  rw [← h]
  exact ⟨runs_together _ _,runs_together _ _⟩

/-- The same tie leaves both balanced phases possible. A further relative
    turn alone takes them to different endpoints. -/
theorem different_futures :
    ∃ x y : PairState, tied x = false ∧ tied y = false ∧
      Balanced (representative (relative x)) ∧ Balanced (representative (relative y)) ∧
      representative (relative (turn.act x)) = ket1 ∧
      representative (relative (turn.act y)) = ket0 := by
  refine ⟨place plusQ,place minusQ,by decide,by decide,
    (balance_iff _).mpr (by decide),(balance_iff _).mpr (by decide),?_,?_⟩
  · rw [show relative (turn.act (place plusQ)) = opposed from ?_]
    · exact phases_at_four.2.1
    · funext ⟨i,t⟩; fin_cases i <;> cases t <;> rfl
  · rw [show relative (turn.act (place minusQ)) = agree from ?_]
    · exact phases_at_four.1
    · funext ⟨i,t⟩; fin_cases i <;> cases t <;> rfl

/-- Advancing only the data ring flips the tie. A persistent tie that permits
    common re-entry forbids this intervention until it is released or rewritten. -/
theorem intervention_changes_tie (o : PairState) : tied (turn.act o) = !tied o := by
  rw [tie_reading,turn_relative,tie_reading]
  change decide (xor (relative o (0,true)) true = xor (relative o (0,false)) false) =
    !decide (relative o (0,false) = relative o (0,true))
  cases relative o (0,false) <;> cases relative o (0,true) <;> rfl

end ReentryStudy
