/-
name: APFSEO_The_book_of_the_rebuilt_pair_can_be_kept_in_the_two_listed_cells_and_a_question_of_book_and_rings_is_asked_with_the_first_drive_as_the_only_scratch_place_and_then_put_back
title: The book of the rebuilt pair can be kept in the two listed cells, and a question of book and rings is asked with the first drive as the only scratch place and then put back
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What the rotating reference lets us ask" (Closet apf-seo/mobius-admission-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. member, all_inputs, inside: the two cells as a set of records.
 2. local_read, raw_ask, drive_back: the question, and the drive got back from outputs 3 and 7.
 3. repair_inside, repair_tracks, rotated_book, local_iff: everything as it was, with the cells changed over if asked.
note: On the original two-ring form as wires and readings. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheRecordBookInTwoListedCellsAndTheWordThatAsksAndPutsBack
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

open APFMark.Inside LawsOfForm

theorem member (z : Mem) (p : Rd 1) :
    p ∈ book z ↔ value (z.1 (if p.2 then 1 else 0)) = true := by
  cases p with | mk i b => cases b <;> simp [book,bits]

/-- The output relation only depends on the Boolean values inside the rings. -/
theorem inside (z u : Mem) (o : PairState) (hz : tracks z o)
    (e : ∀ j, value (u.2 j) = value (z.2 j)) : tracks u o := by
  obtain ⟨r,⟨a,b,rfl⟩,rfl⟩ := hz
  have f : readsCell (firstOf u) = readsCell (firstOf z) :=
    Prod.ext (e 0) (funext fun k => e _)
  have s : readsCell (secondOf u) = readsCell (secondOf z) :=
    Prod.ext (e 9) (funext fun k => e _)
  have u0 : APFPaper5.K1.SideAndRing.held (readsCell (firstOf u)) := f.symm ▸ a
  have u1 : APFPaper5.K1.SideAndRing.held (readsCell (secondOf u)) := s.symm ▸ b
  refine ⟨_,⟨u0,u1,rfl⟩,?_⟩
  funext ⟨i,t⟩
  fin_cases i <;> cases t <;> exact e _

theorem all_inputs (o : PairState) (B : Book) : ∃ z, encodes z o B := by
  obtain ⟨r,hr⟩ := ofMarks.every 1 o
  refine ⟨withBook (pack r) B,inside (pack r) _ _ ⟨r,all_pairs _,hr⟩ (fun _ => rfl),?_⟩
  ext ⟨i,t⟩
  rw [member]
  fin_cases i <;> cases t <;> simp [withBook,value_normal']
  rfl

theorem local_read (P : Question) (z : Mem) :
    see z (localTest P) = P (book z) (raw z) := by
  rw [localTest,mux,mux,test_correct]
  rfl

theorem rotated_book (P : Question) (σ : Equiv.Perm (Fin 2)) (z : Mem) (i : Fin 2) :
    (repaired P σ z).1 (σ i) = z.1 i := by
  change drawCell G.dims (runWire G.dims (ask P) z)
    (if σ.symm (σ i) = 0 then .var 2 else .var 1) = _
  rw [Equiv.symm_apply_apply]
  fin_cases i <;> rfl

theorem raw_ask (P : Question) (z : Mem) : raw (runWire G.dims (ask P) z) = raw z := rfl

theorem drive_back (z : Mem) (o : PairState) (t : tracks z o) :
    reconstruct o = value (z.2 0) := by
  obtain ⟨r,⟨a,b,rfl⟩,rfl⟩ := t
  exact (drive ⟨firstOf z,a⟩).symm

theorem repair_inside (P : Question) (σ : Equiv.Perm (Fin 2)) (z : Mem)
    (o : PairState) (t : tracks z o) :
    ∀ j, value ((repaired P σ z).2 j) = value (z.2 j) := by
  have a : value ((repaired P σ z).2 0) = value (z.2 0) := by
    change see (runWire G.dims (ask P) z) (test reconstruct) = _
    rw [test_correct,raw_ask,raw_out _ _ t,drive_back z o t]
  intro j
  fin_cases j
  · exact a
  all_goals rfl

theorem repair_tracks (P : Question) (σ : Equiv.Perm (Fin 2)) (z : Mem)
    (o : PairState) (t : tracks z o) : tracks (repaired P σ z) o :=
  inside z _ o t (repair_inside P σ z o t)

theorem local_iff (P : Question) (σ : Equiv.Perm (Fin 2)) (w : W) (z : Mem) :
    follows z (withCheck P σ w) ↔ P (book z) (raw z) = true ∧ follows (repaired P σ z) w := by
  unfold follows
  rw [APFMark.Words.a_word_can_follow_exactly_when_it_runs,
      APFMark.Words.a_word_can_follow_exactly_when_it_runs,← local_read P z]
  constructor
  · rintro ⟨y,_,⟨_,rfl⟩,_,⟨h,rfl⟩,_,⟨_,rfl⟩,e⟩
    exact ⟨h,y,e⟩
  · rintro ⟨h,y,e⟩
    exact ⟨y,_,⟨trivial,rfl⟩,_,⟨h,rfl⟩,_,⟨trivial,rfl⟩,e⟩

end WireCheck
