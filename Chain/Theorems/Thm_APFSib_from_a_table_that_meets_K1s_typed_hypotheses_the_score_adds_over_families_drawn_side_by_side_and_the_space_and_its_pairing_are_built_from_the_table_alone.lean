/-
name: APFSib_from_a_table_that_meets_K1s_typed_hypotheses_the_score_adds_over_families_drawn_side_by_side_and_the_space_and_its_pairing_are_built_from_the_table_alone
title: From a table that meets K1's typed hypotheses, the score adds over families drawn side by side, and the space and its pairing are built from the table alone
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research (K1 packet, file 7, commit 1398fe017), 21 December 2026, 23:00 Pacific; on the author's word to her,
 22:55: "we have the table, that note is old, go find it and correct the note"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. The number of two families drawn side by side is the sum of their numbers. K1's table on records adds over them, on the side of
    the preparations and on the side of the tests. A family's score is the sum of its members' scores.
 2. Take the table of completed scores alone. Its formal combinations of preparations, with those that every test reads as nought put
    to nought, are the numbers on the n rings. The same holds on the side of the tests. The score that comes down is the occupant's
    score times a positive number.
 3. So any table that meets K1's typed hypotheses, with a positive multiple, has what Paper 5's theorem of the ordered score asks and
    gives (Supplement v7.33, lines 353 to 382): additive on each side, the space from its scores, a nondegenerate pairing, the
    exchange forced to be the identity, a faithful nonnegative diagonal, and a ledger form that is the score itself, symmetric and
    positive definite.
 4. Families of the occupant's own readings add in the same way.
note: It joins rows 528, 560, 906 and 3760. Paper 5's disjoint coarse-graining is read as drawing families side by side; that reading is before the Auditor. It is said of a table that meets the typed hypotheses, and does not show that every occupant has one. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheTableOfCompletedScoresItsTwoReadingsAndTheNumberOfAFamilyOfReadings
import Theorems.Thm_APFSib_in_a_context_of_held_rings_all_it_tells_apart_is_read_off_its_rings_against_one_of_them_and_an_occupant_of_B06_there_has_K1s_typed_form_on_its_own_records
import Definitions.Def_APFSib_AContextOfHeldRingsWhatARecordAllowsAFamilyThatIsEverythingAndWhatK1AsksOfAScore

set_option autoImplicit false

namespace APFSib.K1FromTheTable

open APFPaper5.K1 APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K1OnRecordsOfTallies APFOccupant.AnyRings

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFSib.K1Finish APFBuilder.K1OnHeldRings

open APFSib.MobiusOccupant.ContextHoldReach

variable {n : ℕ}

/-- **1. The number of two families drawn side by side is the sum of their numbers.** -/
theorem numbers_of_families_side_by_side_add (f f' : FamilyN n) :
    tallyNum (tallyN (f ++ f')) = tallyNum (tallyN f) + tallyNum (tallyN f') := by
  funext k
  simp only [tallyNum, families_drawn_side_by_side_add, numN_add, Pi.add_apply, map_add]

/-- **2. K1's table on records is separately additive.** Any costs, any marks: drawn side by side, two families of
preparations score the sum of their scores with every test, and two families of tests with every preparation. -/
theorem K1s_table_adds_over_families_side_by_side {W : Type*} [Fintype W] (w : W → ℝ) (mark : Fin n × Bool → W → Bool)
    (f f' : FamilyN n) (z : Fin n → ℂ) :
    recordForm w mark z (tallyNum (tallyN (f ++ f'))) =
        recordForm w mark z (tallyNum (tallyN f)) + recordForm w mark z (tallyNum (tallyN f')) ∧
      recordForm w mark (tallyNum (tallyN (f ++ f'))) z =
        recordForm w mark (tallyNum (tallyN f)) z + recordForm w mark (tallyNum (tallyN f')) z := by
  have hc : ∀ (a b : Fin n → ℂ) (o : Fin n × Bool), outCoord (a + b) o = outCoord a o + outCoord b o := by
    intro a b o; obtain ⟨k, x⟩ := o; cases x <;> simp [outCoord]
  rw [numbers_of_families_side_by_side_add]
  constructor
  · simp only [recordForm, tableForm, hc, mul_add, Finset.sum_add_distrib]
  · simp only [recordForm, tableForm, hc, add_mul, Finset.sum_add_distrib]

/-- 3. A family's score with a test is the sum of its members' scores with it. -/
theorem a_familys_score_is_the_sum_of_its_members {F : (Fin n → ℂ) → (Fin n → ℂ) → ℝ} (h : IsBilinear F)
    (f : FamilyN n) (z : Fin n → ℂ) :
    F z (tallyNum (tallyN f)) = (f.map fun c => F z (tallyNum (waysN c))).sum := by
  have h0 : F z 0 = 0 := by simpa using h.2.2.2 0 z 0
  induction f with
  | nil =>
      have : tallyNum (tallyN ([] : FamilyN n)) = 0 := by funext k; simp [tallyNum, tallyN, numN]
      rw [this, h0]; rfl
  | cons c f ih =>
      have e : tallyNum (tallyN (c :: f)) = tallyNum (waysN c) + tallyNum (tallyN f) := by
        have := numbers_of_families_side_by_side_add [c] f
        rwa [a_members_tally_is_its_ways] at this
      rw [e, h.2.2.1, ih, List.map_cons, List.sum_cons]

theorem the_table_is_the_same_in_either_order (c : ℝ) (r : Fin n) (v w : List (RMove n)) :
    table c r v w = table c r w v := by
  have h := the_score_of_a_completed_word_is_the_pairing_of_its_classes r
  have s : ∀ x y : Fin n → ℂ, score x y = score y x := fun x y => by
    rw [score_eq, score_eq]; exact Finset.sum_congr rfl fun i _ => term_symm _ _
  unfold table; rw [← h v w, ← h w v, s]

theorem the_two_readings_are_one (c : ℝ) (r : Fin n) : byPreparations c r = byTests c r := by
  unfold byPreparations byTests
  congr 1; funext v w; exact the_table_is_the_same_in_either_order c r v w

/-- What the table reads as nought is what has class nought (row 3760, statement 5). -/
theorem the_radical_is_what_has_class_nought (c : ℝ) (hc : 0 < c) (r : Fin n) :
    LinearMap.ker (byTests c r) = LinearMap.ker (Finsupp.linearCombination ℝ (runClass r)) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, the_numbers_on_the_rings_are_the_words_over_their_radical r x]
  have e : ∀ v, byTests c r x v = c * x.sum fun w a => a * wordScore r v w := by
    intro v
    rw [byTests, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, table]; ring
  constructor
  · intro h v
    have := congrFun h v
    rw [e v] at this
    exact (mul_eq_zero.1 this).resolve_left hc.ne'
  · intro h; funext v; rw [e v, h v, mul_zero]; rfl

/-- **4. The space is built from the table.** Take the table of completed scores alone. Its formal combinations of
preparations, with those that every test reads as nought put to nought, are the numbers on the `n` rings, each
preparation going to its class; the same on the side of the tests; and the score that comes down to them is `c` times
the occupant's score. -/
theorem the_space_is_the_tables_own (c : ℝ) (hc : 0 < c) (r : Fin n) :
    ∃ (eP : ((List (RMove n) →₀ ℝ) ⧸ LinearMap.ker (byTests c r)) ≃ₗ[ℝ] (Fin n → ℂ))
      (eE : ((List (RMove n) →₀ ℝ) ⧸ LinearMap.ker (byPreparations c r)) ≃ₗ[ℝ] (Fin n → ℂ)),
      (∀ w, eP (Submodule.Quotient.mk (Finsupp.single w 1)) = runClass r w) ∧
      (∀ v, eE (Submodule.Quotient.mk (Finsupp.single v 1)) = runClass r v) ∧
      ∀ v w, c * score (eE (Submodule.Quotient.mk (Finsupp.single v 1)))
        (eP (Submodule.Quotient.mk (Finsupp.single w 1))) = table c r v w := by
  have sur : LinearMap.range (Finsupp.linearCombination ℝ (runClass r)) = ⊤ := by
    rw [Finsupp.range_linearCombination]; exact the_classes_runs_make_from_one_ring_span r
  let q := (Finsupp.linearCombination ℝ (runClass (n := n) r)).quotKerEquivOfSurjective (LinearMap.range_eq_top.1 sur)
  have k1 := the_radical_is_what_has_class_nought (n := n) c hc r
  have k2 : LinearMap.ker (byPreparations (n := n) c r) = LinearMap.ker (Finsupp.linearCombination ℝ (runClass r)) := by
    rw [the_two_readings_are_one]; exact k1
  have hq : ∀ w, q (Submodule.Quotient.mk (Finsupp.single w 1)) = runClass r w := fun w => by
    change Finsupp.linearCombination ℝ (runClass r) (Finsupp.single w 1) = _
    simp
  refine ⟨(Submodule.quotEquivOfEq _ _ k1).trans q, (Submodule.quotEquivOfEq _ _ k2).trans q, fun w => ?_, fun v => ?_,
    fun v w => ?_⟩
  · rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]; exact hq w
  · rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]; exact hq v
  · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk, Submodule.quotEquivOfEq_mk, hq, hq,
      the_score_of_a_completed_word_is_the_pairing_of_its_classes r v w]
    rfl

/-- **5. Any table that meets K1's typed hypotheses has all that Paper 5's theorem of the ordered score asks and all that
it gives** (lines 353 to 382). It is additive on each side over families drawn side by side; its space is built from
its scores alone; the pairing that comes down is nondegenerate; the exchange that carries each preparation to its test
is forced to be the identity; the diagonal is faithful and nonnegative; so the ledger form is the score itself, symmetric and
positive definite, and no part of it alternates. -/
theorem the_ordered_score_from_the_table {F : (Fin n → ℂ) → (Fin n → ℂ) → ℝ} {c : ℝ} (hc : 0 < c) (h : MeetsK1 F c)
    (r : Fin n) :
    (∀ (f f' : FamilyN n) z, F z (tallyNum (tallyN (f ++ f'))) = F z (tallyNum (tallyN f)) + F z (tallyNum (tallyN f')) ∧
      F (tallyNum (tallyN (f ++ f'))) z = F (tallyNum (tallyN f)) z + F (tallyNum (tallyN f')) z) ∧
    (∃ (eP : ((List (RMove n) →₀ ℝ) ⧸ LinearMap.ker (byTests c r)) ≃ₗ[ℝ] (Fin n → ℂ))
      (eE : ((List (RMove n) →₀ ℝ) ⧸ LinearMap.ker (byPreparations c r)) ≃ₗ[ℝ] (Fin n → ℂ)),
      ∀ v w, F (eE (Submodule.Quotient.mk (Finsupp.single v 1))) (eP (Submodule.Quotient.mk (Finsupp.single w 1))) =
        table c r v w) ∧
    IsNondegenerate F ∧
    (∀ θ : (Fin n → ℂ) ≃ₗ[ℝ] (Fin n → ℂ), (∀ w, θ (runClass r w) = runClass r w) → θ = LinearEquiv.refl ℝ _) ∧
    FaithfulNonnegDiagonal F (LinearEquiv.refl ℝ (Fin n → ℂ)) ∧
    (∀ x y, ledgerForm F (LinearEquiv.refl ℝ (Fin n → ℂ)) x y = F x y) ∧
    (∀ x y, F x y = F y x) ∧ (∀ x, 0 ≤ F x x ∧ (F x x = 0 → x = 0)) ∧
    ∀ x y, orientationForm F (LinearEquiv.refl ℝ (Fin n → ℂ)) x y = 0 := by
  obtain ⟨hF, bil, non, diag, _, ex⟩ := h
  have sym : ∀ x y, F x y = F y x := fun x y => by
    rw [hF, hF, score_eq, score_eq]
    exact congrArg (c * ·) (Finset.sum_congr rfl fun i _ => term_symm _ _)
  refine ⟨fun f f' z => ?_, ?_, non, ex r, diag, fun x y => ?_, sym, fun x => ⟨diag.1 x, diag.2 x⟩, fun x y => ?_⟩
  · rw [numbers_of_families_side_by_side_add]; exact ⟨bil.2.2.1 _ _ _, bil.1 _ _ _⟩
  · obtain ⟨eP, eE, _, _, h3⟩ := the_space_is_the_tables_own c hc r
    exact ⟨eP, eE, fun v w => by rw [hF]; exact h3 v w⟩
  · simp only [ledgerForm, LinearEquiv.refl_apply]; rw [sym y x]; ring
  · simp only [orientationForm, LinearEquiv.refl_apply]; rw [sym y x]; ring

/-- **6. The same for families of the occupant's own readings** (the outputs read against ring 0), on each side. -/
theorem the_table_adds_over_families_of_readings {F : (Fin n → ℂ) → (Fin n → ℂ) → ℝ} {c : ℝ} (h : MeetsK1 F c)
    (f f' : List (Outs n)) (z : Fin n → ℂ) :
    F z (famNum (f ++ f')) = F z (famNum f) + F z (famNum f') ∧
      F (famNum (f ++ f')) z = F (famNum f) z + F (famNum f') z := by
  obtain ⟨_, bil, _⟩ := h
  have e : famNum (f ++ f') = famNum f + famNum f' := by simp [famNum]
  rw [e]; exact ⟨bil.2.2.1 _ _ _, bil.1 _ _ _⟩

end APFSib.K1FromTheTable
