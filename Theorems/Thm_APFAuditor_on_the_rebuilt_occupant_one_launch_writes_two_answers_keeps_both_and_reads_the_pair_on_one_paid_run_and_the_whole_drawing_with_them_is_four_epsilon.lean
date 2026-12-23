/-
name: APFAuditor_on_the_rebuilt_occupant_one_launch_writes_two_answers_keeps_both_and_reads_the_pair_on_one_paid_run_and_the_whole_drawing_with_them_is_four_epsilon
title: On the rebuilt occupant one launch writes two answers, keeps both and reads the pair on one paid run, and the whole drawing with them is four epsilon
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 296, on Sib 665 and builder 631 and 632, Closet 80f74fdf8, auditor/296/check294, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. reach: from the seat of two rings, one output of the first is drawn and then one of the second. The first mark stays. The bills are one epsilon and two.
 2. matchOnly: a word that turns the rings so that only a chosen pair reads true, redraws the pair and turns back can follow exactly when both marks match the pair, at capacity two epsilon.
 3. paidFuture: with any word after it, exactly when that word can run and the capacity holds the pair with all that the word draws.
 4. wholeTrial: with the whole drawing after it, the run is a protocol of the occupant's own joint, draws the family exactly, is allowed, and is billed four epsilon.
note: An offered family of writes and of tests that succeed. Which answer is written is not chosen by the occupant, a wrong test does not run and leaves no record, and the writes are not identified with the
 branches of a trial. That a number says how often an answer comes is a reading, and is not ruled. No probability rule is derived from the inputs. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_TwoAnswersWrittenOnTwoRingsAndTheWordThatReadsAPairOfThem
import Theorems.Thm_APFBuilder_the_rebuilt_occupant_meets_B06s_nine_sentences_holds_every_distinction_of_its_context_and_has_K1s_typed_form_on_its_own_records_at_a_whole_bill_of_two_n_k_epsilon
import Definitions.Def_APFBuilder_TheRebuiltOccupantItsListItsTasksItsRecordsItsSeatAndWhatItCarries

set_option autoImplicit false

namespace APFAuditor.Register296

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (cap : ∀ g, e * (2 * g : ℕ) ≤ C g)

theorem mask (a b : Bool) (r : Rd 2) :
    readAgainst ((selectPair a b).act (m.outs 2 (seatM m 2).1)) r = true ↔ r ∈ marks a b := by
  have ht : readAgainst (m.outs 2 (seatM m 2).1) = fun _ => true := funext (seatM_reads m 2)
  rw [selectPair, a_lifted_hold_acts_on_the_readings, ht]
  obtain ⟨i,x⟩ := r
  fin_cases i <;> cases x <;> cases a <;> cases b <;> decide

theorem reach (a b : Bool) :
    Executes (stepM m) (drawAll [keyA a]) (seatM m 2) (first m a) ∧
    Executes (stepM m) (drawAll [keyB b]) (first m a) (cut m a b) ∧
    keyA a ∈ (cut m a b).2 ∧
    calibration e 2 (resource 2 ⟨2,drawAll [keyA a]⟩) = e ∧
    calibration e 2 (resource 2 ⟨2,drawAll [keyA a,keyB b]⟩) = e * 2 := by
  refine ⟨⟨_,⟨rfl,seatM_reads m 2 _⟩,rfl⟩,⟨_,⟨rfl,seatM_reads m 2 _⟩,rfl⟩,
    by simp [cut,marks],?_,?_⟩
  · simp [bill,drawn_drawAll]
  · simp [bill,drawn_drawAll,keyA,keyB]

theorem reversible (a b : Bool) : ∃ back, undoes a b back := by
  obtain ⟨back,h,_⟩ := every_hold_has_a_reverse_that_is_a_hold (selectPair a b)
  exact ⟨back,h⟩

theorem restored (a b : Bool) (back : Hold 3) (hu : undoes a b back) :
    m.outs 2 (out m a b back).1 = m.outs 2 (seatM m 2).1 := by
  simp only [out,m.acts]
  exact hu _

theorem through (a b : Bool) (back : Hold 3) (hu : undoes a b back)
    {g : ℕ} (tail : Word Fr 2 g) (z : StM m g) :
    Executes (stepM m) (readTwo a b back tail) (cut m a b) z ↔
    Executes (stepM m) tail (out m a b back) z := by
  let y : StM m 2 := (m.act 2 (selectPair a b) (seatM m 2).1, marks a b)
  have h : ∀ r ∈ y.2, readAgainst (m.outs 2 y.1) r = true := by
    intro r hr
    dsimp only [y]
    rw [m.acts]
    exact (mask m a b r).2 hr
  have rise : stepM m 2 2 (.hold (selectPair a b)) (cut m a b) y :=
    ⟨rfl,fun r hr => (h r hr).trans (seatM_reads m 2 r).symm⟩
  have keep : ∀ r ∈ y.2, stepM m 2 2 (.draw r) y y :=
    fun r hr => ⟨Prod.ext rfl (Finset.insert_eq_of_mem hr).symm,h r hr⟩
  have down : stepM m 2 2 (.hold back) y (out m a b back) := by
    refine ⟨rfl,fun r hr => ?_⟩
    rw [restored m a b back hu,seatM_reads,h r hr]
  have ha := keep (keyA a) (by simp [y, marks])
  have hb := keep (keyB b) (by simp [y, marks])
  constructor
  · rintro ⟨y₁,⟨e₁,_⟩,y₂,⟨e₂,_⟩,y₃,⟨e₃,_⟩,y₄,⟨e₄,_⟩,rest⟩
    have e1 : y₁ = y := e₁
    rw [e1] at e₂
    have e2 : y₂ = y := e₂.trans ha.1.symm
    rw [e2] at e₃
    have e3 : y₃ = y := e₃.trans hb.1.symm
    rw [e3] at e₄
    have e4 : y₄ = out m a b back := e₄
    exact e4 ▸ rest
  · exact fun hs => ⟨y,rise,y,ha,y,hb,_,down,hs⟩

theorem accepts (a b x y : Bool) (back : Hold 3) (hu : undoes a b back) :
    (∃ z, Executes (stepM m) (readTwo a b back (.nil 2)) (cut m x y) z) ↔ x = a ∧ y = b := by
  constructor
  · rintro ⟨_,s,⟨hs,h⟩,_⟩
    have ok (r : Rd 2) (hr : r ∈ marks x y) : r ∈ marks a b := by
      have u := h r hr
      rw [hs] at u
      change readAgainst (m.outs 2 (m.act 2 (selectPair a b) (seatM m 2).1)) r =
        readAgainst (m.outs 2 (seatM m 2).1) r at u
      rw [m.acts,seatM_reads] at u
      exact (mask m a b r).1 u
    have ha := ok (keyA x) (by simp [marks])
    have hb := ok (keyB y) (by simp [marks])
    simpa [keyA,keyB,marks] using And.intro ha hb
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,(through m x y back hu _ _).2 rfl⟩

theorem paidFuture (a b : Bool) (back : Hold 3) (hu : undoes a b back)
    {g : ℕ} (tail : Word Fr 2 g) :
    CtM m e C 2 (seatM m 2) ⟨g,writeRead a b back tail⟩ ↔
      (∃ z, Executes (stepM m) tail (out m a b back) z) ∧
      e * ((marks a b ∪ drawn tail).card : NNReal) ≤ C 2 := by
  have dr : drawn (writeRead a b back tail) = marks a b ∪ drawn tail := by
    simp [writeRead,readTwo,drawn,marks,Finset.insert_union,Finset.insert_comm]
  constructor
  · rintro ⟨⟨z,w,⟨hw,_⟩,v,⟨hv,_⟩,h⟩,c⟩
    subst w
    subst v
    refine ⟨⟨z,(through m a b back hu _ _).1 h⟩,?_⟩
    rw [bill] at c
    simpa only [dr] using c
  · rintro ⟨⟨z,h⟩,c⟩
    refine ⟨⟨z,_,⟨rfl,seatM_reads m 2 _⟩,_,⟨rfl,seatM_reads m 2 _⟩,
      (through m a b back hu _ _).2 h⟩,?_⟩
    rw [bill]
    simpa only [dr] using c

theorem readPrice (a b : Bool) (back : Hold 3) (hu : undoes a b back) :
    CtM m e C 2 (seatM m 2) ⟨2,writeRead a b back (.nil 2)⟩ ↔ e * 2 ≤ C 2 := by
  rw [paidFuture m e C a b back hu]
  have ok : ∃ z, Executes (stepM m) (.nil 2) (out m a b back) z := ⟨_,rfl⟩
  rw [and_iff_right ok]
  simp [marks,drawn,keyA,keyB]

theorem matchOnly (a b x y : Bool) (back : Hold 3) (hu : undoes a b back) :
    CtM m e C 2 (cut m x y) ⟨2,readTwo a b back (.nil 2)⟩ ↔
      (x = a ∧ y = b) ∧ e * 2 ≤ C 2 := by
  change (∃ z, Executes (stepM m) (readTwo a b back (.nil 2)) (cut m x y) z) ∧
    calibration e 2 (resource 2 ⟨2,readTwo a b back (.nil 2)⟩) ≤ C 2 ↔ _
  rw [accepts m a b x y back hu,bill]
  simp [drawn,readTwo,keyA,keyB]

theorem allKeys (a b : Bool) (back : Hold 3) : drawn (completed a b back) = Finset.univ := by
  simp [completed,writeRead,readTwo,drawn,drawn_drawAll]

include cap in
theorem wholeTrial (a b : Bool) (back : Hold 3) (hu : undoes a b back) :
    (⟨2,occupantM m e C cap 2⟩ : Sigma fun g => OriginalAlignment (CtM m e C g) (DM m e C cap g)) ∈
      actualJointM m e C cap ∧
    whole 2 ∈ JM m e C cap 2 (occupantM m e C cap 2).carried ∧
    CtM m e C 2 (seatM m 2) (whole 2).val ∧
    DrawsExactly (kept 2) (sufficientM m e C cap 2) (usesM m e C cap 2) (fun _ => True)
      (pr 2 (completed a b back)) (occupantM m e C cap 2).carried ∧
    CtM m e C 2 (seatM m 2) ⟨2,completed a b back⟩ ∧
    calibration e 2 (resource 2 ⟨2,completed a b back⟩) = e * 4 := by
  refine ⟨the_rebuilt_occupant_is_irreducibly_joint m e C cap 2 (by decide),
    (the_rebuilt_occupant_draws_its_family m e C cap 2).1,the_whole_reading_follows m e C cap 2,
    ⟨fun t _ => (drawsM_iff m e C cap _ t).2 ?_,fun t _ _ => (none_is_left_out m e C cap 2).1 t⟩,?_,?_⟩
  · change _ ∈ drawn (completed a b back)
    rw [allKeys]
    exact Finset.mem_univ _
  · apply (paidFuture m e C a b back hu _).2
    have ok (r : Rd 2) (_ : r ∈ (Finset.univ : Finset (Rd 2)).toList) :
        readAgainst (seen m (out m a b back)).1 r = true := by
      change readAgainst (m.outs 2 (out m a b back).1) r = true
      rw [restored m a b back hu,seatM_reads]
    obtain ⟨_,hy,_⟩ := drawAll_runs _ _ ok
    obtain ⟨z,hz,_⟩ := a_run_seen_is_the_sight_of_a_run m _ _ _ hy
    refine ⟨⟨z,hz⟩,?_⟩
    rw [drawn_drawAll,Finset.toList_toFinset,Finset.union_eq_right.mpr (Finset.subset_univ _),Finset.card_univ]
    simpa [Rd] using cap 2
  · rw [bill]
    change e * ((drawn (completed a b back)).card : NNReal) = _
    rw [allKeys]
    norm_num [Rd]

end APFAuditor.Register296
