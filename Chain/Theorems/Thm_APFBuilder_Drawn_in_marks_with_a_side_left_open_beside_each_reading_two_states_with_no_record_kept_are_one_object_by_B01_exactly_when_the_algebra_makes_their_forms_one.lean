/-
name: APFBuilder_Drawn_in_marks_with_a_side_left_open_beside_each_reading_two_states_with_no_record_kept_are_one_object_by_B01_exactly_when_the_algebra_makes_their_forms_one
title: Drawn in marks with a side left open beside each reading, two states with no record kept are one object by B01 exactly when the algebra makes their forms one
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, B01 and line C5 of the calculus (Closet builder/665), 23 December 2026. Research, carried under record 196. Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. the_reading_is_drawn, the_form_reads.
 2. what_may_follow_is_what_the_form_reads.
 3. one_object_exactly_when_the_calculus_makes_their_forms_one.
 4. all_knocked_once_the_form_is_drawn_otherwise_and_is_the_same.
 as_drawn_reads, a_row_reads, all_of_reads, turned_back_reads, every_output_is_listed, each_has_its_own_side, drawings_need, raw_after_reads, one_object_reads_alike: for these.
note: That a state is its form is a reading and is not shown. States with a record kept and merged families are not covered. B01 stays in the count. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheFormOfAStateOfHeldRingsDrawnInMarksWithASideLeftOpenBesideEachOutputReadAgainstRing0
import Theorems.Thm_APFBuilder_K2_to_K5_and_the_closing_theorem_are_proved_on_the_rebuilt_occupant_with_the_rule_for_what_follows_a_kept_record_left_open_and_the_five_on_the_tree_are_had_from_them
import Definitions.Def_APFBuilder_WhatMayBeDoneAndWhatIsLeftOnTheBookOnceARecordIsKeptLeftOpenAndTheStepsBySuchARule

set_option autoImplicit false

namespace APFBuilder.StatesAsForms

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFBuilder.AnyRule LawsOfForm

variable {n : ℕ}

theorem as_drawn_reads (ρ : ℕ → Bool) (b : Bool) : eval ρ (asDrawn b) = b := by cases b <;> rfl

theorem a_row_reads (ρ : ℕ → Bool) (l : List Expr) : eval ρ (join l) = l.any (eval ρ) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [join, eval, ih]

theorem all_of_reads (ρ : ℕ → Bool) (l : List Expr) : eval ρ (allOf l) = l.all (eval ρ) := by
  rw [allOf, eval, a_row_reads]
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.any_cons, List.all_cons, Bool.not_or, ih, eval, Bool.not_not]

theorem turned_back_reads (ρ : ℕ → Bool) (a b x y : Expr) : eval ρ (turnedBack a b x y) = (against (eval ρ a) (eval ρ b) (eval ρ x) (eval ρ y)).1 := by
  simp only [turnedBack, a_row_reads, List.any_cons, List.any_nil, all_of_reads, List.all_cons, List.all_nil, eval]
  cases eval ρ a <;> cases eval ρ b <;> cases eval ρ x <;> cases eval ρ y <;> rfl

/-- **1. The drawn reading reads as the reading.** -/
theorem the_reading_is_drawn (ρ : ℕ → Bool) (z : Outs (n + 1)) (o : Rd n) : eval ρ (readingOf z o) = readAgainst z o := by
  obtain ⟨r, s⟩ := o
  cases s
  · simp only [readingOf, readAgainst, turned_back_reads, as_drawn_reads, Bool.false_eq_true, if_false]
  · simp only [readingOf, readAgainst, turned_back_reads, as_drawn_reads, eval, if_true]
    cases z (0, false) <;> cases z (0, true) <;> cases z (r.succ, false) <;> cases z (r.succ, true) <;> rfl

theorem every_output_is_listed (o : Rd n) : o ∈ listed n := by
  obtain ⟨r, s⟩ := o; cases s <;> simp [listed]

theorem each_has_its_own_side : Function.Injective (sideOf (n := n)) := by
  rintro ⟨r, s⟩ ⟨r', s'⟩ h
  cases s <;> cases s' <;> simp only [sideOf, Bool.false_eq_true, if_true, if_false] at h
  · have : r = r' := Fin.ext (by omega)
    rw [this]
  · exfalso; omega
  · exfalso; omega
  · have : r = r' := Fin.ext (by omega)
    rw [this]

theorem the_form_reads (ρ : ℕ → Bool) (z : Outs (n + 1)) : eval ρ (formOf z) = true ↔ ∀ o : Rd n, ρ (sideOf o) = true → readAgainst z o = true := by
  simp only [formOf, eval, a_row_reads, Bool.not_eq_true', List.any_eq_false, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, all_of_reads,
    List.all_cons, List.all_nil, the_reading_is_drawn]
  constructor
  · intro h o ho; have := h o (every_output_is_listed o); rw [ho] at this; simpa using this
  · intro h o _ q; have k : ρ (sideOf o) = true ∧ readAgainst z o = false := by simpa using q
    rw [h o k.1] at k; exact absurd k.2 (by decide)

variable [ru : AfterARecord] (m : Made)

theorem drawings_need (L : List (Rd n)) (x y : StM m n) (e : Executes (stepAny m) (drawAll L) x y) : ∀ o ∈ L, readAgainst (m.outs n x.1) o = true := by
  induction L generalizing x with
  | nil => exact fun o h => absurd h List.not_mem_nil
  | cons a L ih =>
    obtain ⟨z, ⟨hz, h1⟩, r⟩ := e
    intro o ho
    rcases List.mem_cons.1 ho with rfl | h
    · exact h1
    · have := ih z r o h; rwa [hz] at this

omit ru in
theorem raw_after_reads (l : List (Hold n)) (z : Outs (n + 1)) : readAgainst (rawAfter l z) = doneTo l (readAgainst z) := by
  induction l generalizing z with
  | nil => rfl
  | cons h l ih => show readAgainst (rawAfter l ((lift h).act z)) = doneTo l (h.act (readAgainst z)); rw [ih, a_lifted_hold_acts_on_the_readings]

/-- **2. What may follow is what the form reads.** From a state with no record kept, any holds and then the drawing of any outputs can be done exactly when the form
of the rings after those holds reads marked with the sides of just those outputs taken. -/
theorem what_may_follow_is_what_the_form_reads (l : List (Hold n)) (S : Finset (Rd n)) (x : StM m n) (hx : x.2 = ∅) :
    (∃ y, Executes (stepAny m) (testWord l S) x y) ↔ eval (taking S) (formOf (rawAfter l (m.outs n x.1))) = true := by
  rw [the_form_reads, raw_after_reads]
  have t : ∀ o : Rd n, taking S (sideOf o) = true ↔ o ∈ S := fun o => by
    simp only [taking, decide_eq_true_eq]
    exact ⟨fun ⟨p, hp, e⟩ => each_has_its_own_side e ▸ hp, fun h => ⟨o, h, rfl⟩⟩
  refine (AnyRule.what_runs_after_holds m l _ x hx).trans ⟨?_, fun h => ?_⟩
  · rintro ⟨z, _, hz, y, e⟩ o ho
    rw [← hz]; exact drawings_need m _ z y e o (Finset.mem_toList.2 ((t o).1 ho))
  · obtain ⟨z, h1, h2, _⟩ := AnyRule.holds_run m l x hx
    obtain ⟨y, hy, _⟩ := AnyRule.drawings_run m S.toList z fun o ho => by rw [h2]; exact h o ((t o).2 (Finset.mem_toList.1 ho))
    exact ⟨z, h1, h2, y, hy⟩

variable (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

include hC in
theorem one_object_reads_alike (x y : StM m n) (hx : x.2 = ∅) (hy : y.2 = ∅)
    (h : APFB01.physicalClass (CtAny m eps C n) x = APFB01.physicalClass (CtAny m eps C n) y) : readAgainst (m.outs n x.1) = readAgainst (m.outs n y.1) := by
  have h' : CtAny m eps C n x = CtAny m eps C n y := congrArg (Quot.lift (fun z => CtAny m eps C n z) fun _ _ h => h) h
  have up : ∀ x y : StM m n, x.2 = ∅ → CtAny m eps C n x = CtAny m eps C n y → ∀ o, readAgainst (m.outs n x.1) o = true → readAgainst (m.outs n y.1) o = true := by
    intro x y hx e o ho
    have c := (AnyRule.the_completed_run m eps C hC [] x hx).2.1
    rw [e] at c
    obtain ⟨z, r⟩ := c.1
    exact drawings_need m _ y z r o (Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ho⟩))
  funext o
  exact Bool.eq_iff_iff.2 ⟨up x y hx h' o, up y x hy h'.symm o⟩

include hC in
/-- **3. B01's object is the calculus's own equality.** Two states of a context, with no record kept, are one object by B01 exactly when the algebra of the mark makes
their two forms one. -/
theorem one_object_exactly_when_the_calculus_makes_their_forms_one (x y : StM m n) (hx : x.2 = ∅) (hy : y.2 = ∅) :
    APFB01.physicalClass (CtAny m eps C n) x = APFB01.physicalClass (CtAny m eps C n) y ↔ Algebra (formOf (m.outs n x.1)) (formOf (m.outs n y.1)) := by
  refine ⟨fun h => LawsOfForm.Proof.complete fun ρ => ?_, fun h => AnyRule.what_reads_alike_is_one_object m eps C x y hx hy ?_⟩
  · have r := one_object_reads_alike m eps C hC x y hx hy h
    rw [Bool.eq_iff_iff, the_form_reads, the_form_reads, r]
  · have v := LawsOfForm.Proof.sound h
    funext o
    have key : ∀ z : Outs (n + 1), eval (taking {o}) (formOf z) = readAgainst z o := fun z => by
      rw [Bool.eq_iff_iff, the_form_reads]
      refine ⟨fun h => h o (by simp [taking]), fun h p hp => ?_⟩
      have : p = o := by simpa [taking, eq_comm, each_has_its_own_side.eq_iff] using hp
      rw [this]; exact h
    rw [← key, ← key]; exact v _

omit ru in
/-- **4. The common knock is worked out, and not put in.** A form and that of the same rings all knocked once are drawn from different marks, and the calculus makes them one. -/
theorem all_knocked_once_the_form_is_drawn_otherwise_and_is_the_same (z : Outs (n + 1)) :
    Algebra (formOf (cknock z)) (formOf z) ∧ ((fun o => asDrawn (cknock z o)) ≠ fun o => asDrawn (z o)) := by
  refine ⟨LawsOfForm.Proof.complete fun ρ => ?_, fun h => ?_⟩
  · rw [Bool.eq_iff_iff, the_form_reads, the_form_reads, (read_against_one_more_ring_the_common_knock_changes_nothing z).1]
  · have a := congrFun h (0, false); have b := congrFun h (0, true)
    have same : ∀ p q : Bool, asDrawn p = asDrawn q → p = q := by decide
    have a := same _ _ a; have b := same _ _ b
    change xor (z (0, true)) true = z (0, false) at a
    change xor (z (0, false)) false = z (0, true) at b
    revert a b; cases z (0, false) <;> cases z (0, true) <;> decide

end APFBuilder.StatesAsForms
