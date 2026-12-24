/-
name: APFSEO_The_two_models_charge_differently_for_one_run_one_record_is_enough_if_only_the_relative_stage_is_asked_and_no_one_original_word_is_an_exchange_for_every_book
title: The two models charge differently for one run, one record is enough if only the relative stage is asked, and no one original word is an exchange for every book
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What the rotating reference lets us ask" (Closet apf-seo/mobius-admission-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. literal_step, rebuilt_step, common_on_outputs, rActs, lActs: the same moves, and their bills.
 2. one_suffices: a shorter word reaches the relative stage at one record.
 3. exchange_admitted, need_history: the book has to be carried for the exchange.
note: On the original two-ring form as wires and readings. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheExchangeAsAOneHoldWord
import Theorems.Thm_APFSEO_For_each_starting_book_every_word_of_the_rebuilt_pair_becomes_one_original_word_that_runs_exactly_when_it_runs_at_each_worlds_own_full_capacity
import Definitions.Def_APFSEO_AWordOfHoldsAndDrawsWrittenAsOriginalWiresAndReadings

set_option autoImplicit false

set_option linter.unnecessarySeqFocus false

namespace WireCheck

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open RingExperiment RawRotation

open APFMark.Inside APFMark.Wired LawsOfForm

theorem rActs (z : Mem) (o : PairState) (hz : tracks z o) :
    tracks (runWire G.dims knockSecondWire z) (turn.act o) := by
  obtain ⟨r,⟨a,b,rfl⟩,rfl⟩ := hz
  rw [(each_knock_is_one_wire_of_the_context_of_two z).2]
  exact ⟨_,(the_original_knocks_are_holds z a b).2,ofMarks.acts 1 turn _⟩

theorem lActs (z : Mem) (o : PairState) (hz : tracks z o) :
    tracks (runWire G.dims knockFirstWire z) ((oneKnock 0).act o) := by
  obtain ⟨r,⟨a,b,rfl⟩,rfl⟩ := hz
  rw [(each_knock_is_one_wire_of_the_context_of_two z).1]
  exact ⟨_,(the_original_knocks_are_holds z a b).1,ofMarks.acts 1 (oneKnock 0) _⟩

theorem common_on_outputs (o : PairState) :
    turn.act ((oneKnock 0).act o) = (commonHold 2).act o := by
  funext ⟨i,b⟩
  fin_cases i <;> cases b <;> simp [Hold.act,mono,turn,oneKnock,commonHold]

theorem literal_step (z : Mem) (o : PairState) (t : tracks z o) :
    ∃ y, Executes APFMark.Words.step (start (.nil G)) z y ∧
      tracks y (doneTo (rotating [turn]) o) := by
  refine ⟨_,⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,?_⟩
  have a := rActs _ _ (lActs _ _ (rActs _ _ t))
  rw [common_on_outputs] at a
  exact a

theorem rebuilt_step (eps : NNReal) :
    let w : Word Fr 1 1 := .cons (.hold turn) (.cons (.hold (commonHold 2)) (.nil 1))
    calibration eps 1 (resource 1 ⟨1,w⟩) = 0 := by
  intro w
  rw [bill]
  change eps * ((∅ : Finset (Rd 1)).card : NNReal) = 0
  simp

/-- If only the relative midpoint is required, a single record is sharp.
    These shortcuts drop the prescribed path and absolute phase. -/
theorem one_suffices (z : Mem) (hz : tracks z (place opposed)) (q : Rel)
    (hq : q = plusQ ∨ q = minusQ) :
    ∃ (w : W) (y : Mem) (o : PairState), Executes APFMark.Words.step w z y ∧
      tracks y o ∧ relative o = q ∧ (charge w).card = 1 := by
  rcases hq with rfl|rfl
  · refine ⟨.cons left (.nil G),_,_,⟨_,⟨trivial,rfl⟩,rfl⟩,lActs _ _ hz,?_,?_⟩
    · funext ⟨i,b⟩
      fin_cases i <;> cases b <;> rfl
    · change (APFMark.Words.keptFrag G G G left ∪ ∅).card = 1
      simp [left_keeps]
  · refine ⟨.cons right (.nil G),_,_,⟨_,⟨trivial,rfl⟩,rfl⟩,rActs _ _ hz,?_,?_⟩
    · funext ⟨i,b⟩
      fin_cases i <;> cases b <;> rfl
    · change (APFMark.Words.keptFrag G G G right ∪ ∅).card = 1
      simp [right_keeps]

theorem exchange_admitted (m : Made) (x : StM m 1) (eps : NNReal) :
    CtM m eps (fun _ => eps * 2) 1 x exchangeWord ↔ allowed m exchangeHold x := by
  constructor
  · rintro ⟨⟨y,u,a,_⟩,_⟩
    exact ⟨u,a⟩
  · rintro ⟨u,a⟩
    exact ⟨⟨u,u,a,rfl⟩,budget _ _⟩

/-- A single original word tested against the same bare rings cannot
    implement exchange for every book unless the representation carries more. -/
theorem need_history :
    ¬ ∃ v : W, ∀ (x : StM ofMarks 1) (z : Mem), tracks z (ofMarks.outs 1 x.1) →
      (follows z v ↔ CtM ofMarks 1 (fun _ => 1 * 2) 1 x exchangeWord) := by
  rintro ⟨v,h⟩
  obtain ⟨⟨y,e⟩,a⟩ := (both_routes ofMarks).1
  have t : tracks (pack y.1) (ofMarks.outs 1 y.1) := ⟨_,all_pairs _,rfl⟩
  have b := h (y.1,∅) _ t
  have c := h y _ t
  rw [exchange_admitted,exchange_iff] at b
  rw [exchange_admitted] at c
  exact (a y e).2.2 (c.mp (b.mpr (Or.inl rfl)))

end WireCheck
