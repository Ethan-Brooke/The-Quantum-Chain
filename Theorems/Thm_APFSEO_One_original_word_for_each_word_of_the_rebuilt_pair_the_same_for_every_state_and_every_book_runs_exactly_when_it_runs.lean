/-
name: APFSEO_One_original_word_for_each_word_of_the_rebuilt_pair_the_same_for_every_state_and_every_book_runs_exactly_when_it_runs
title: One original word for each word of the rebuilt pair, the same for every state and every book, runs exactly when it runs
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What the rotating reference lets us ask" (Closet apf-seo/mobius-admission-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. listed, knocks_keep, permutes, held_encodes, setBit_book, draw_encodes: what each move does to the two cells.
 2. held_iff, draw_iff, program_runs: block by block.
 3. uniform_admission: the whole, at each world's own full capacity.
note: On the original two-ring form as wires and readings. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheOriginalBlockForEachHoldAndEachDraw
import Theorems.Thm_APFSEO_The_book_of_the_rebuilt_pair_can_be_kept_in_the_two_listed_cells_and_a_question_of_book_and_rings_is_asked_with_the_first_drive_as_the_only_scratch_place_and_then_put_back
import Definitions.Def_APFSEO_TheRecordBookInTwoListedCellsAndTheWordThatAsksAndPutsBack

set_option autoImplicit false

set_option linter.unnecessarySeqFocus false

namespace WireCheck

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open RingExperiment RawRotation

open APFMark.Inside LawsOfForm

theorem listed (z : Mem) (r : ofMarks.X 1) (h : DrawnAs z r) (i : Fin 2) :
    z.1 i = (r i).1.1 0 := by
  obtain ⟨_,_,rfl⟩ := h
  fin_cases i <;> rfl

theorem knocks_keep (r : MarkRing) (n : ℕ) :
    (knockR^[n] r).1.1 0 = r.1.1 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih

theorem permutes (h : Hold 2) (z : Mem) (o : PairState) (t : tracks z o) (i : Fin 2) :
    (runAll (wires h) z).1 i = z.1 (h.σ i) := by
  obtain ⟨r,hr,_⟩ := t
  have k : DrawnAs (runAll (wires h) z) (ofMarks.act 1 h r) :=
    Classical.choose_spec (every_hold_is_run_by_the_original_wires h) _ _ hr
  rw [listed _ _ k, listed _ _ hr]
  exact knocks_keep (r (h.σ i)) (knocksOf (h.b i) (h.c i))

theorem held_encodes (h : Hold 2) (z : Mem) (o : PairState) (B : Book)
    (e : encodes z o B) : encodes (heldNext h z) (h.act o) B := by
  have u := repair_tracks (okHold h) h.σ z o e.1
  refine ⟨next_tracks _ _ _ u,?_⟩
  have a : (heldNext h z).1 = z.1 := by
    funext i
    exact (permutes h _ _ u i).trans (rotated_book _ _ _ i)
  rw [← e.2]
  unfold book
  rw [a]

theorem setBit_book (p : Rd 1) (u : Mem) :
    book (runWire G.dims (setBit p) u) = insert p (book u) := by
  ext ⟨i,b⟩
  rw [member,Finset.mem_insert,member]
  obtain ⟨j,c⟩ := p
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;>
    simp only [Prod.mk.injEq, eq_self, true_and, Bool.false_eq_true, Bool.true_eq_false, false_or]
  · exact iff_of_true rfl (Or.inl trivial)
  · exact Iff.rfl
  · exact Iff.rfl
  · exact iff_of_true rfl (Or.inl trivial)

theorem draw_encodes (p : Rd 1) (z : Mem) (o : PairState) (B : Book)
    (e : encodes z o B) : encodes (drawnNext p z) o (insert p B) := by
  have u := repair_tracks (okDraw p) 1 z o e.1
  constructor
  · apply inside _ _ _ u
    intro j
    fin_cases j <;> rfl
  · have a : (repaired (okDraw p) 1 z).1 = z.1 :=
      funext fun i => rotated_book _ 1 _ i
    rw [drawnNext,setBit_book,← e.2]
    unfold book
    rw [a]

theorem held_iff (h : Hold 2) (v : W) (z : Mem) :
    follows z (block (.hold h) v) ↔
      guardFor (book z) h (raw z) = true ∧ follows (heldNext h z) v := by
  rw [block,local_iff,bare_iff]
  rfl

theorem draw_iff (p : Rd 1) (v : W) (z : Mem) :
    follows z (block (.draw p) v) ↔
      relative (raw z) p = true ∧ follows (drawnNext p z) v := by
  rw [block,local_iff]
  exact and_congr_right fun _ => bare_iff [setBit p] v _

theorem program_runs (m : Made) (l : List (Fr 1 1)) (x : StM m 1) (z : Mem)
    (e : encodes z (m.outs 1 x.1) x.2) :
    follows z (program l) ↔ ∃ y, Executes (stepM m) (emit l) x y := by
  induction l generalizing x z with
  | nil =>
    constructor
    · exact fun _ => ⟨x,rfl⟩
    · exact fun _ => bare_total [] z
  | cons f l ih =>
    change follows z (block f (program l)) ↔ _
    cases f with
    | hold h =>
      have a := held_encodes h _ _ _ e
      rw [← m.acts] at a
      have b := ih (m.act 1 h x.1,x.2) _ a
      rw [held_iff,e.2,raw_out _ _ e.1,b]
      unfold guardFor
      rw [decide_eq_true_eq,← guard_iff]
      constructor
      · rintro ⟨⟨_,rfl,hp⟩,y,hy⟩
        exact ⟨y,_,⟨rfl,hp⟩,hy⟩
      · rintro ⟨y,_,⟨rfl,hp⟩,hy⟩
        exact ⟨⟨_,rfl,hp⟩,y,hy⟩
    | draw p =>
      have a := draw_encodes p _ _ _ e
      have b := ih (x.1,insert p x.2) _ a
      rw [draw_iff,raw_out _ _ e.1,b]
      constructor
      · rintro ⟨hp,y,hy⟩
        exact ⟨y,_,⟨rfl,hp⟩,hy⟩
      · rintro ⟨y,_,⟨rfl,hp⟩,hy⟩
        exact ⟨hp,y,hy⟩

/-- A translation independent of the state, including the initial record book. -/
theorem uniform_admission (w : WordFrom Fr 1) :
    ∃ v : W, ∀ (m : Made) (eps : NNReal) (x : StM m 1) (z : Mem),
      encodes z (m.outs 1 x.1) x.2 →
      (follows z v ↔ CtM m eps (fun _ => eps * 2) 1 x w) := by
  obtain ⟨k,w⟩ := w
  obtain ⟨l,e⟩ := flatten w
  rw [e]
  refine ⟨program l,?_⟩
  intro m eps x z t
  rw [program_runs _ _ _ _ t]
  exact ⟨fun h => ⟨h,budget _ _⟩,fun h => h.1⟩

end WireCheck
