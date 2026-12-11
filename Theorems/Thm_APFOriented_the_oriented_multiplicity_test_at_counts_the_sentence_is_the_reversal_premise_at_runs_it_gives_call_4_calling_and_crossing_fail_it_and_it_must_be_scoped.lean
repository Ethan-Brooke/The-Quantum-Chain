/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOriented_the_oriented_multiplicity_test_at_counts_the_sentence_is_the_reversal_premise_at_runs_it_gives_call_4_calling_and_crossing_fail_it_and_it_must_be_scoped
title: The oriented-multiplicity test: at counts the sentence is the reversal premise; at runs it gives call 4;
 Spencer-Brown's calling and crossing fail it; and it must be scoped
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 22:41 Pacific: "Proceed", to this seat's offer to type
 oriented multiplicity as a candidate basement sentence in a test world, not installed, and see which of the sum and
 space calls become theorems. Rulings named: call 3 (record 109; record 139: a held way with its sign turned counts
 as minus that way, wherever it is counted); call 4 (record 109: a run of hops is read only through its oriented
 count); call 24 (record 119: a place may hold the same context more than once). Imported: the sentence's
 definitions (this seat, same day); row 516 (the Auditor's sign-free end at a place), and through it row 406 and
 the grid's end, row 371.
status: PROVED, on the named hypotheses of each statement. The sentence is not installed and is no input.
statement: in words.
 1. A mark drawn beside its reverse has the oriented multiplicity of nothing.
 2, 3. Where every count by a table reads a drawing only through its oriented multiplicity, the reverse turns the
    table over, in the first slot and in the second.
 4. And back: where the reverse turns the table over in the first slot, every such count reads a drawing only
    through its oriented multiplicity. At counts the sentence is the reversal premise, no more and no less.
 5. A run's oriented count is the oriented multiplicity of its drawing.
 6. So a reading of runs that reads only oriented multiplicity reads a run only through its oriented count:
    call 4's form.
 7. The grid's end, with the sentence at runs in place of call 4.
 8. The end at a place (row 516's form), with the sentence at counts in place of the reversal premise.
 9. Control, calling: a reading in Spencer-Brown's manner reads a mark drawn twice as drawn once; the oriented
    multiplicities differ.
 10. Control, crossing: read his way, a hop forward and a hop back are alike; their oriented multiplicities are
    1 and -1. This is the cube of 4 December.
 11. Control, scope: whether a mark is drawn at all tells a mark beside its reverse from nothing, though their
    oriented multiplicities agree. So the sentence is false of some readings, and must be said of the counts and
    runs it is meant for.
note: What it shows. One sentence, said of counts and of runs, does the work of call 3 (in its reverse form, so with
 call 2's setting not needed at the end at a place) and of call 4, and it is what makes repeats count (call 24's
 content, against calling). Statement 4 shows that at counts it adds nothing to the reversal premise: it is that
 premise said once for counts and runs together. What it does not show. That the sentence follows from the
 basement: Spencer-Brown's arithmetic fails it (9, 10). That it is true of every record: it is not (11; Sib's
 record dichotomy is the ring world's case). Anything about the other sum and space calls. No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to
 K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOriented_OrientedMultiplicityMarksDrawnSideBySideAddAndAMarkBesideItsReverseLeavesNothingACandidateBasementSentence
import Theorems.Thm_APFAuditor_the_end_at_a_place_by_opposite_way_multiplicities_two_families_whose_ways_less_their_reverses_agree_are_one_object_with_no_number_and_no_sign_read_of_the_outputs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

namespace APFOriented.Test

open APFOriented

variable {X : Type*}

/-- **1. A mark drawn beside its reverse has the oriented multiplicity of nothing.** -/
theorem a_mark_beside_its_reverse_has_the_oriented_multiplicity_of_nothing [DecidableEq X]
    (rev : X → X) (hrev : Function.Involutive rev) (w : X) :
    omult rev (fun y => once w y + once (rev w) y) = omult rev (fun _ => 0) := by
  funext x
  have e1 : (rev x = w) ↔ (x = rev w) := ⟨fun h => by rw [← h, hrev], fun h => by rw [h, hrev]⟩
  have e2 : (rev x = rev w) ↔ (x = w) := ⟨fun h => hrev.injective h, fun h => by rw [h]⟩
  simp only [omult, once, e1, e2]
  ring

/-- **2. Call 3 at counts, first slot, from the sentence.** If every count by a table, with the drawing in the
first slot, reads a drawing only through its oriented multiplicity, the reverse turns the table over in that
slot. -/
theorem call_3_first_slot_from_the_sentence_at_counts [Fintype X] [DecidableEq X]
    (rev : X → X) (hrev : Function.Involutive rev) (P : X → X → ℤ)
    (h : ∀ m, ReadsOnlyOrientedMultiplicity rev (countFirst P m)) (w w' : X) :
    P (rev w) w' = -P w w' := by
  have e := h (once w') _ _ (a_mark_beside_its_reverse_has_the_oriented_multiplicity_of_nothing rev hrev w)
  simp only [countFirst, once, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero] at e
  linarith

/-- **3. Call 3 at counts, second slot, from the sentence.** -/
theorem call_3_second_slot_from_the_sentence_at_counts [Fintype X] [DecidableEq X]
    (rev : X → X) (hrev : Function.Involutive rev) (P : X → X → ℤ)
    (h : ∀ m, ReadsOnlyOrientedMultiplicity rev (countSecond P m)) (w w' : X) :
    P w (rev w') = -P w w' := by
  have e := h (once w) _ _ (a_mark_beside_its_reverse_has_the_oriented_multiplicity_of_nothing rev hrev w')
  simp only [countSecond, once, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero] at e
  linarith

/-- **4. And back: where the reverse turns the table over in the first slot, every count with the drawing in
that slot reads a drawing only through its oriented multiplicity.** So at counts the sentence is the reversal
premise, no more and no less. -/
theorem at_counts_the_sentence_is_the_reversal_premise [Fintype X]
    (rev : X → X) (hrev : Function.Involutive rev) (P : X → X → ℤ)
    (hP : ∀ w w', P (rev w) w' = -P w w') (m : Drawing X) :
    ReadsOnlyOrientedMultiplicity rev (countFirst P m) := by
  intro c c' hc
  set Q : X → ℤ := fun w => ∑ w', P w w' * m w' with hQ
  have hQrev : ∀ w, Q (rev w) = -Q w := by
    intro w
    simp only [hQ, hP, neg_mul, Finset.sum_neg_distrib]
  have form : ∀ d : Drawing X, countFirst P m d = ∑ w, d w * Q w := by
    intro d
    simp only [countFirst, hQ, Finset.mul_sum, mul_assoc]
  have twice : ∀ d : Drawing X, 2 * countFirst P m d = ∑ w, omult rev d w * Q w := by
    intro d
    have re : ∑ w, d w * Q w = ∑ w, d (rev w) * Q (rev w) :=
      (Equiv.sum_comp (Function.Involutive.toPerm rev hrev) (fun w => d w * Q w)).symm
    have re2 : ∑ w, d (rev w) * Q (rev w) = -∑ w, d (rev w) * Q w := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun w _ => by rw [hQrev]; ring
    rw [form]
    simp only [omult, sub_mul, Finset.sum_sub_distrib]
    linarith
  have := twice c
  rw [hc, ← twice c'] at this
  linarith

/-- **5. A run's oriented count is the oriented multiplicity of its drawing.** For any count of runs that goes
up one for a hop forward along an axis and down one for a hop back. -/
theorem a_runs_oriented_count_is_the_oriented_multiplicity_of_its_drawing {d : ℕ}
    (cnt : List (Fin d × Bool) → Fin d → ℤ) (h0 : cnt [] = 0)
    (hs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)),
      cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (w : List (Fin d × Bool)) (i : Fin d) :
    cnt w i = omult hopBack (runDrawing w) (i, true) := by
  simp only [omult, hopBack, runDrawing, Bool.not_true]
  induction w with
  | nil => simp [h0]
  | cons h w ih =>
    rw [hs, Pi.add_apply, ih]
    obtain ⟨j, b⟩ := h
    by_cases hj : j = i
    · subst hj
      cases b <;> simp <;> ring
    · have hji : i ≠ j := fun e => hj e.symm
      cases b <;> simp [hji, hj]

/-- **6. Call 4 from the sentence at runs.** A reading of runs that reads a run only through the oriented
multiplicity of its drawing reads it only through its oriented count. -/
theorem call_4_from_the_sentence_at_runs {d : ℕ}
    (cnt : List (Fin d × Bool) → Fin d → ℤ) (h0 : cnt [] = 0)
    (hs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)),
      cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (r : List (Fin d × Bool) → Bool)
    (hr : ∀ w w', omult hopBack (runDrawing w) = omult hopBack (runDrawing w') → r w = r w') :
    ∃ f : (Fin d → ℤ) → Bool, ∀ w, r w = f (cnt w) := by
  have key : ∀ w w', cnt w = cnt w' → r w = r w' := by
    intro w w' hc
    apply hr
    funext ⟨i, b⟩
    have e1 := a_runs_oriented_count_is_the_oriented_multiplicity_of_its_drawing cnt h0 hs w i
    have e2 := a_runs_oriented_count_is_the_oriented_multiplicity_of_its_drawing cnt h0 hs w' i
    have ec := congrFun hc i
    cases b
    · simp only [omult, hopBack, Bool.not_false, Bool.not_true] at e1 e2 ⊢
      linarith
    · rw [← e1, ← e2, ec]
  classical
  refine ⟨fun v => if hv : ∃ w, cnt w = v then r hv.choose else false, fun w => ?_⟩
  have hv : ∃ w', cnt w' = cnt w := ⟨w, rfl⟩
  dsimp only
  rw [dif_pos hv]
  exact key _ _ hv.choose_spec.symm

/-- **7. The grid's end with call 4 replaced by the sentence at runs.** -/
theorem the_grids_end_with_the_sentence_in_place_of_call_4 {P C ι : Type*} {d : ℕ}
    (hop : Fin d × Bool → P → P) (o : P) (reach : List (Fin d × Bool) → P)
    (cnt : List (Fin d × Bool) → Fin d → ℤ) (hr0 : reach [] = o)
    (hrs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), reach (h :: w) = hop h (reach w))
    (h0 : cnt [] = 0)
    (hs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)),
      cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (hconn : ∀ p : P, ∃ w, reach w = p) (ρ : ι → P → Bool) (ctx : P → C)
    (hB01 : ∀ p q : P, (∀ k, ρ k p = ρ k q) → p = q) (hA : ∀ p q : P, ctx p = ctx q)
    (hOM : ∀ k, ∀ w w', omult hopBack (runDrawing w) = omult hopBack (runDrawing w') →
      ρ k (reach w) = ρ k (reach w'))
    (hnp : ∀ w, reach w = o → cnt w = 0) :
    ∃ e : P ≃ (Fin d → ℤ), e o = 0 ∧ (∀ (i : Fin d) (p : P), e (hop (i, true) p) = e p + Pi.single i 1) ∧
      ∀ (i : Fin d) (p : P), e (hop (i, false) p) = e p - Pi.single i 1 :=
  APFPaper6.GridFromRecords.so_where_no_run_with_a_count_comes_back_the_places_are_the_grid hop o reach cnt hr0
    hrs h0 hs hconn ρ ctx hB01 hA
    (fun k => Or.inr (call_4_from_the_sentence_at_runs cnt h0 hs (fun w => ρ k (reach w)) (hOM k))) hnp

/-- **8. The end at a place with the sentence at counts in place of the reversal premise** (row 516's form):
two families with the same differences of opposite multiplicities are one object. -/
theorem the_end_at_a_place_with_the_sentence_in_place_of_the_reversal_premise {O ι : Type*}
    (obj : APFOne.FamilyOnTheRing.Family → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hcounts : ∀ k, ∃ (P : APFSib.UnitWays.UWay → APFSib.UnitWays.UWay → ℤ) (m : APFSib.UnitWays.Tally)
      (g : ℤ → ℤ → Bool),
      (∀ m', ReadsOnlyOrientedMultiplicity APFSib.UnitWays.oppU (countFirst P m')) ∧
      (∀ m', ReadsOnlyOrientedMultiplicity APFSib.UnitWays.oppU (countSecond P m')) ∧
      ∀ fam, ρ k (obj fam) = g (APFOne.FamilyOnTheRing.countOne P m fam) (APFOne.FamilyOnTheRing.countTwo P fam))
    (fam fam' : APFOne.FamilyOnTheRing.Family)
    (h : ∀ w, APFOne.FamilyOnTheRing.tallyOf fam w - APFOne.FamilyOnTheRing.tallyOf fam (APFSib.UnitWays.oppU w) =
      APFOne.FamilyOnTheRing.tallyOf fam' w - APFOne.FamilyOnTheRing.tallyOf fam' (APFSib.UnitWays.oppU w)) :
    obj fam = obj fam' := by
  have hrev : Function.Involutive APFSib.UnitWays.oppU := by
    rintro ⟨a, b, c⟩
    simp [APFSib.UnitWays.oppU]
  refine APFAuditor.DifferencesRoute.end_at_a_place_by_opposite_multiplicities obj ρ hB01 (fun k => ?_) fam fam' h
  obtain ⟨P, m, g, h1, h2, hg⟩ := hcounts k
  exact ⟨P, m, g, call_3_first_slot_from_the_sentence_at_counts _ hrev P h1,
    fun w w' => call_3_second_slot_from_the_sentence_at_counts _ hrev P h2 w w', hg⟩

/-- **9. Control: calling.** A reading in Spencer-Brown's manner reads a mark drawn twice as drawn once, while
the oriented multiplicities differ wherever the mark is not its own reverse. -/
theorem control_calling_reads_twice_as_once_and_the_sentence_does_not [DecidableEq X]
    (rev : X → X) (x : X) (hx : rev x ≠ x) :
    (∀ {β : Type*} (r : Drawing X → β), ReadsOnlyWhichAreDrawn r → r (fun y => 2 * once x y) = r (once x)) ∧
    omult rev (fun y => 2 * once x y) ≠ omult rev (once x) := by
  refine ⟨fun r hr => hr _ _ fun y => ?_, fun he => ?_⟩
  · by_cases hy : y = x <;> simp [once, hy]
  · have := congrFun he x
    simp [omult, once, hx] at this

/-- **10. Control: crossing, the cube.** Read Spencer-Brown's way, a crossing crossed again is none and a hop is
its own reverse: a hop forward and a hop back are read alike, while their oriented multiplicities differ. -/
theorem control_crossing_reads_a_hop_and_its_way_back_alike_and_the_sentence_does_not :
    ((([((0 : Fin 1), true)].count ((0 : Fin 1), true) + [((0 : Fin 1), true)].count ((0 : Fin 1), false)) % 2) =
      (([((0 : Fin 1), false)].count ((0 : Fin 1), true) + [((0 : Fin 1), false)].count ((0 : Fin 1), false)) % 2)) ∧
    omult hopBack (runDrawing [((0 : Fin 1), true)]) ((0 : Fin 1), true) = 1 ∧
    omult hopBack (runDrawing [((0 : Fin 1), false)]) ((0 : Fin 1), true) = -1 := by
  refine ⟨by decide, ?_, ?_⟩ <;> simp [omult, hopBack, runDrawing]

/-- **11. Control: the sentence is not true of every reading.** Whether a mark is drawn at all tells a mark
drawn beside its reverse from nothing, though their oriented multiplicities agree. So the sentence must be scoped
to the readings it is said of. -/
theorem control_a_reading_of_presence_does_not_read_only_oriented_multiplicity [DecidableEq X]
    (rev : X → X) (hrev : Function.Involutive rev) (x : X) :
    ¬ ReadsOnlyOrientedMultiplicity rev (fun c : Drawing X => decide (c x = 0)) := by
  intro h
  have e := h _ _ (a_mark_beside_its_reverse_has_the_oriented_multiplicity_of_nothing rev hrev x)
  by_cases hx : x = rev x
  · simp [once, ← hx] at e
  · simp [once, hx] at e

end APFOriented.Test
