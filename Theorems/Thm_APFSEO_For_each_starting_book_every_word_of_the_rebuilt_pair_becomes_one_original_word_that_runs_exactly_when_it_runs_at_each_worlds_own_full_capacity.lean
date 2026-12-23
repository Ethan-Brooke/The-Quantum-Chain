/-
name: APFSEO_For_each_starting_book_every_word_of_the_rebuilt_pair_becomes_one_original_word_that_runs_exactly_when_it_runs_at_each_worlds_own_full_capacity
title: For each starting book every word of the rebuilt pair becomes one original word that runs exactly when it runs, at each worlds own full capacity
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What the rotating reference lets us ask" (Closet apf-seo/mobius-admission-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. flatten, next_tracks, translated_runs: draws and holds, one by one.
 2. budget, admission: one word for all states and prices.
note: Here the word depends on the book it starts with. On the original two-ring form as wires and readings. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_AWordOfHoldsAndDrawsWrittenAsOriginalWiresAndReadings
import Theorems.Thm_APFSEO_Any_yes_or_no_question_of_the_four_outputs_is_asked_by_one_wire_and_one_reading_of_a_listed_cell_and_the_word_goes_on_exactly_when_the_answer_is_yes
import Theorems.Thm_APFSEO_On_the_original_pair_no_word_reaches_the_half_and_half_stage_from_clear_places_without_a_record_whatever_the_states_on_the_way
import Definitions.Def_APFSEO_AQuestionOfTheFourOutputsPutOnAListedCell
import Definitions.Def_APFSEO_ClearPlacesAndRingsWhoseTwoOutputsAgree

set_option autoImplicit false

namespace WireCheck

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open RingExperiment RawRotation

open APFMark.Inside

/-- No restriction to a particular spelling of a rebuilt word. -/
theorem flatten {g k : ℕ} (w : Word Fr g k) :
    ∃ l : List (Fr g g), (⟨k,w⟩ : WordFrom Fr g) = ⟨g,emit l⟩ := by
  induction w with
  | nil g => exact ⟨[],rfl⟩
  | @cons g h k f w ih =>
    obtain ⟨l,hl⟩ := ih
    have e := congrArg (fun q : WordFrom Fr h =>
        (⟨q.1,Word.cons f q.2⟩ : WordFrom Fr g)) hl
    cases f with
    | hold a => exact ⟨.hold a :: l,e⟩
    | draw p => exact ⟨.draw p :: l,e⟩

theorem next_tracks (h : Hold 2) (z : Mem) (o : PairState) (t : tracks z o) :
    tracks (runAll (wires h) z) (h.act o) := by
  obtain ⟨r,hr,rfl⟩ := t
  exact ⟨ofMarks.act 1 h r,
    Classical.choose_spec (every_hold_is_run_by_the_original_wires h) _ _ hr,
    ofMarks.acts 1 h r⟩

theorem translated_runs (m : Made) (l : List (Fr 1 1)) (x : StM m 1) (z : Mem)
    (t : tracks z (m.outs 1 x.1)) :
    follows z (translate x.2 l) ↔ ∃ y, Executes (stepM m) (emit l) x y := by
  induction l generalizing x z with
  | nil =>
    constructor
    · exact fun _ => ⟨x,rfl⟩
    · exact fun _ => bare_total [] z
  | cons f l ih =>
    cases f with
    | hold h =>
      have a := next_tracks h _ _ (sample_tracks (guardFor x.2 h) _ _ t)
      rw [← m.acts] at a
      have b := ih (m.act 1 h x.1,x.2) _ a
      rw [translate,check_iff,raw_out _ _ t,bare_iff, b]
      unfold guardFor
      rw [decide_eq_true_eq,← guard_iff]
      constructor
      · rintro ⟨⟨_,rfl,hp⟩,y,hy⟩
        exact ⟨y,_,⟨rfl,hp⟩,hy⟩
      · rintro ⟨y,_,⟨rfl,hp⟩,hy⟩
        exact ⟨⟨_,rfl,hp⟩,y,hy⟩
    | draw p =>
      have a := sample_tracks (fun o => relative o p) _ _ t
      have b := ih (x.1,insert p x.2) _ a
      rw [translate,check_iff,raw_out _ _ t, b]
      constructor
      · rintro ⟨hp,y,hy⟩
        exact ⟨y,_,⟨rfl,hp⟩,hy⟩
      · rintro ⟨y,_,⟨rfl,hp⟩,hy⟩
        exact ⟨hp,y,hy⟩

theorem budget (eps : NNReal) (w : WordFrom Fr 1) :
    calibration eps 1 (resource 1 w) ≤ eps * 2 := by
  rw [bill]
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ eps by exact zero_le)
  have h : (drawn w.2).card ≤ 2 := by
    simpa [Rd] using Finset.card_le_univ (drawn w.2)
  exact_mod_cast h

/-- One original word for each rebuilt continuation and specified initial book.
    Uniform over all represented inputs, Made realizations and unit prices.
    Each context is tested at its own two-record capacity. -/
theorem admission (B : Book) (w : WordFrom Fr 1) :
    ∃ v : W, ∀ (m : Made) (eps : NNReal) (x : StM m 1) (z : Mem),
      x.2 = B → tracks z (m.outs 1 x.1) →
      (follows z v ↔ CtM m eps (fun _ => eps * 2) 1 x w) := by
  obtain ⟨k,w⟩ := w
  obtain ⟨l,e⟩ := flatten w
  rw [e]
  refine ⟨translate B l,?_⟩
  rintro m eps x z rfl t
  rw [translated_runs _ _ _ _ t]
  exact ⟨fun h => ⟨h,budget _ _⟩,fun h => h.1⟩

end WireCheck
