/-
name: APFSEO_Any_yes_or_no_question_of_the_four_outputs_is_asked_by_one_wire_and_one_reading_of_a_listed_cell_and_the_word_goes_on_exactly_when_the_answer_is_yes
title: Any yes or no question of the four outputs is asked by one wire and one reading of a listed cell, and the word goes on exactly when the answer is yes
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What the rotating reference lets us ask" (Closet apf-seo/mobius-admission-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. mux, test_correct, sample_tracks: the question as an expression, and the rings left as they were.
 2. check_iff: the word with the question in front.
 3. raw_out, bare_iff, bare_total: wires with no reading always run.
note: On the original two-ring form as wires and readings. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_AQuestionOfTheFourOutputsPutOnAListedCell
import Theorems.Thm_APFSEO_On_the_original_two_modulators_a_turn_of_one_ring_keeps_the_record_of_its_own_place_so_a_word_that_turns_both_pays_for_both_places
import Theorems.Thm_APFSEO_After_one_draw_of_a_relative_mark_the_exchange_of_the_two_rings_is_no_longer_allowed_while_the_common_turn_still_is_on_both_runs
import Definitions.Def_APFSEO_TheTwoSingleTurnsAsWiresOfTheOriginalPairAndTheirCharge
import Definitions.Def_APFSEO_WhenAHoldOfThePairIsAllowedAfterADraw

set_option autoImplicit false

namespace WireCheck

open APFPaper1.Continuation APFMark.Inside APFMark.Wired LawsOfForm

open APFBuilder.OccupantRebuilt APFSib.HeldRingWorld APFSib.K1Experiments

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open RingExperiment RawRotation

theorem raw_out (z : Mem) (o : PairState) (h : tracks z o) : raw z = o := by
  obtain ⟨r,⟨a,b,rfl⟩,rfl⟩ := h
  funext ⟨i,b⟩
  fin_cases i <;> cases b <;> rfl

theorem mux (z : Mem) (e : Expr) (f : Bool → Expr) :
    see z (branch e f) = see z (f (see z e)) := by
  change ((! (see z e || ! see z (f false))) || (! (! see z e || ! see z (f true)))) = _
  cases see z e <;> simp

theorem test_correct (P : PairState → Bool) (z : Mem) :
    see z (test P) = P (raw z) := by
  unfold test
  rw [mux,mux,mux,mux]
  change see z (if P (raw z) then .cross .blank else .blank) = _
  cases P (raw z) <;> rfl

theorem sample_tracks (P : PairState → Bool) (z : Mem) (o : PairState)
    (h : tracks z o) : tracks (sampled P z) o := by
  obtain ⟨r,⟨a,b,rfl⟩,rfl⟩ := h
  have eq : (sampled P z).2 = z.2 := by
    funext i
    fin_cases i <;> rfl
  have split : sampled P z = ((sampled P z).1,z.2) := Prod.ext rfl eq
  rw [split]
  refine ⟨_,⟨a,b,rfl⟩,?_⟩
  funext ⟨i,t⟩
  fin_cases i <;> cases t <;> rfl

theorem check_iff (P : PairState → Bool) (z : Mem) (w : W) :
    follows z (checkThen P w) ↔ P (raw z) = true ∧ follows (sampled P z) w := by
  unfold follows
  rw [APFMark.Words.a_word_can_follow_exactly_when_it_runs,
      APFMark.Words.a_word_can_follow_exactly_when_it_runs,← test_correct P z]
  constructor
  · rintro ⟨y,_,⟨_,rfl⟩,_,⟨h,rfl⟩,e⟩
    exact ⟨h,y,e⟩
  · rintro ⟨h,y,e⟩
    exact ⟨y,_,⟨trivial,rfl⟩,_,⟨h,rfl⟩,e⟩

theorem bare_iff (l : List Wire2) (w : W) (z : Mem) :
    follows z (prepend l w) ↔ follows (runAll l z) w := by
  induction l generalizing z with
  | nil => rfl
  | cons v l ih =>
    rw [show runAll (v :: l) z = runAll l (runWire G.dims v z) from rfl,← ih]
    unfold follows
    rw [APFMark.Words.a_word_can_follow_exactly_when_it_runs,
        APFMark.Words.a_word_can_follow_exactly_when_it_runs]
    constructor
    · rintro ⟨y,_,⟨_,rfl⟩,e⟩
      exact ⟨y,e⟩
    · rintro ⟨y,e⟩
      exact ⟨y,_,⟨trivial,rfl⟩,e⟩

theorem bare_total (l : List Wire2) (z : Mem) : follows z (prepend l (.nil G)) := by
  rw [bare_iff]
  exact (APFMark.Words.a_word_can_follow_exactly_when_it_runs _ _ _).mpr ⟨_, rfl⟩

end WireCheck
