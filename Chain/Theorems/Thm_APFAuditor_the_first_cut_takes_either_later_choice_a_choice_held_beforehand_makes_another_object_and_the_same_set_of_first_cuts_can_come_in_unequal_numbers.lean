/-
name: APFAuditor_the_first_cut_takes_either_later_choice_a_choice_held_beforehand_makes_another_object_and_the_same_set_of_first_cuts_can_come_in_unequal_numbers
title: The first cut takes either later choice, a choice held beforehand makes another object, and the same set of first cuts can come in unequal numbers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 296, on Sib 665 and builder 631 and 632, Closet 80f74fdf8, auditor/296/check294, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. firstTest: after the first writing, the later word for either second answer runs exactly when the first mark is the one it asks for.
 2. priorChoice: the states that already hold different second answers have different continuations.
 3. filled: after the whole drawing all four pairs are at one end.
 4. sameSet, unequalBlocks: two blocks of three launches can visit the same set of first cuts, each launch completed at four epsilon, and count one answer once in the one and twice in the other.
note: So a fact of the object at the cut is not yet how often that cut is reached. The blocks are given from outside. They do not contradict a fixed law of sampling. That a number says how often an answer comes is a reading, and is not ruled. No probability rule is derived from the inputs. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_TheLaterWordFromTheFirstCut
import Theorems.Thm_APFAuditor_on_the_rebuilt_occupant_one_launch_writes_two_answers_keeps_both_and_reads_the_pair_on_one_paid_run_and_the_whole_drawing_with_them_is_four_epsilon
import Definitions.Def_APFAuditor_TwoAnswersWrittenOnTwoRingsAndTheWordThatReadsAPairOfThem

set_option autoImplicit false

namespace APFAuditor.Register296

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (cap : ∀ g, e * (2 * g : ℕ) ≤ C g)

theorem firstTest (a b x : Bool) (back : Hold 3) (hu : undoes a b back) :
    (∃ z, Executes (stepM m) (later a b back) (first m x) z) ↔ x = a := by
  have t := accepts m a b x b back hu
  constructor
  · rintro ⟨z,w,⟨hw,_⟩,rest⟩
    subst w
    exact (t.mp ⟨z,rest⟩).1
  · intro e
    obtain ⟨z,h⟩ := t.mpr ⟨e,rfl⟩
    exact ⟨z,cut m x b,⟨rfl,seatM_reads m 2 _⟩,h⟩

include cap in
/-- If the controller has already kept the second choice, there are in
fact two different continuation profiles, even with the same first record. -/
theorem priorChoice (a : Bool) :
    CtM m e C 2 (cut m a false) ≠ CtM m e C 2 (cut m a true) := by
  intro h
  obtain ⟨back,hu⟩ := reversible a false
  have h2 : e * 2 ≤ C 2 := by
    refine le_trans ?_ (cap 2)
    exact mul_le_mul_of_nonneg_left (by norm_num) e.2
  have t := (matchOnly m e C a false a false back hu).2 ⟨⟨rfl,rfl⟩,h2⟩
  rw [h] at t
  exact Bool.noConfusion ((matchOnly m e C a false a true back hu).1 t).1.2

/-- After the literal full reading all four tags are present. Every
preselected pair allows a completion with exactly the same projected endpoint. -/
theorem filled (a b : Bool) (back : Hold 3) (hu : undoes a b back) :
    ∃ z, Executes (stepM m) (completed a b back) (seatM m 2) z ∧
      seen m z = (m.outs 2 (seatM m 2).1,Finset.univ) := by
  let l := (Finset.univ : Finset (Rd 2)).toList
  have ok (r : Rd 2) (_ : r ∈ l) : readAgainst (seen m (out m a b back)).1 r = true := by
    change readAgainst (m.outs 2 (out m a b back).1) r = true
    rw [restored m a b back hu,seatM_reads]
  obtain ⟨y,hy,he⟩ := drawAll_runs _ _ ok
  obtain ⟨z,hz,eq⟩ := a_run_seen_is_the_sight_of_a_run m _ _ _ hy
  have full : y.2 = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro r
    exact what_is_drawn_stays _ _ _ rfl hy r (Or.inl (by simp [l,drawn_drawAll]))
  refine ⟨z,⟨first m a,⟨rfl,seatM_reads m 2 _⟩,cut m a b,⟨rfl,seatM_reads m 2 _⟩,
    (through m a b back hu _ _).2 hz⟩,?_⟩
  rw [eq]
  exact Prod.ext (he.trans (restored m a b back hu)) full

include cap in
/-- All onto three-trial blocks visit the same set of first cuts. Every one can be completed. -/
theorem sameSet (p q : Fin 3 → Bool) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (b : Fin 3 → Bool) :
    Set.range (fun i => first m (p i)) = Set.range (fun i => first m (q i)) ∧
    (∀ u : Fin 3 → Bool, ∀ i, ∃ back,
      undoes (u i) (b i) back ∧
      CtM m e C 2 (seatM m 2) ⟨2,completed (u i) (b i) back⟩ ∧
      calibration e 2 (resource 2 ⟨2,completed (u i) (b i) back⟩) = e * 4) := by
  constructor
  · ext z
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := hq (p i)
      exact ⟨j,congrArg (first m) hj⟩
    · rintro ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := hp (q i)
      exact ⟨j,congrArg (first m) hj⟩
  · intro u i
    obtain ⟨back,hu⟩ := reversible (u i) (b i)
    exact ⟨back,hu,(wholeTrial m e C cap _ _ back hu).2.2.2.2⟩

theorem unequalBlocks :
    ∃ p q : Fin 3 → Bool, Function.Surjective p ∧ Function.Surjective q ∧
      (Finset.univ.filter fun i => p i).card = 1 ∧ (Finset.univ.filter fun i => q i).card = 2 := by
  refine ⟨![true,false,false],![true,true,false],?_,?_,?_,?_⟩
  · intro b
    cases b
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩
  · intro b
    cases b
    · exact ⟨2,rfl⟩
    · exact ⟨0,rfl⟩
  · decide
  · decide

end APFAuditor.Register296
