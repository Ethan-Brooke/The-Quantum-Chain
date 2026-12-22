/-
name: APFSib_merging_as_families_side_by_side_with_no_record_of_which_was_which_and_K1_as_Paper_5_asks_it_on_the_merged_score_run_on_the_rebuilt_occupant
title: Merging as families side by side with no record of which was which, and K1 as Paper 5 asks it on the merged score, run on the rebuilt occupant
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 22 December 2026, 08:50 Pacific (Closet b482ae941), on the author's word to Sib of 08:38 Pacific: "Yes - let's finish k1"; research,
 carried by the builder under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 The author's meaning (record 252, to Sib): two alternatives that Paper 5 merges become one family, side by side, with no record of which was which.
 1. Read by how many members read marked less how many read unmarked, families side by side add, and a mark beside its reverse leaves nothing.
 2, 3. At half of epsilon for each, one reading is read as its completed run is billed, less half of the whole bill; and no other reading has that
    value on one and adds over families side by side.
 4. Where every full reading is met: run each test of one family on each preparation of the other, and read the ends as one family. The score so
    made is the occupant's on single members, does not depend on which tests are run, adds on both sides, and meets K1 as Paper 5 asks it. Two
    families of preparations are one to every test exactly when their oriented multiplicities are the same.
 5. On the rebuilt occupant each member's run, its preparation and then its test, keeps no record and pays nothing until the end is read.
 6. There the merged score is the score of the occupant's own kept records, and the bill of one completed run less half of the whole; and 4 holds.
note: The price of a family's marks is the one a single run's marks have; the installed sentence says that they add and names no price. No apparatus that reads a whole family in one act is built. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AFamilyOfReadingsReadThroughItsOrientedMultiplicityAndTheScoreOfTwoFamiliesMerged
import Theorems.Thm_APFSib_each_score_of_a_test_with_a_preparation_is_the_bill_of_one_completed_run_on_the_occupants_own_context_less_half_of_the_whole_bill
import Definitions.Def_APFSib_CompletedRunsOnAnOccupantWhatTwoReadingsHaveAlikeATestOfAnObjectAndTheRunThatDrawsWhatReadsMarked

set_option autoImplicit false

namespace APFSib.K1Experiments

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable

variable {n : ℕ}

/-- **1. Marks of one kind drawn side by side add, and a mark drawn beside its reverse leaves nothing.** -/
theorem the_installed_sentence (L L' : List (Outs n)) (o : Outs n) (i : Rd n) :
    oriented (L ++ L') i = oriented L i + oriented L' i ∧ oriented [o, fun j => !o j] i = 0 := by
  refine ⟨by simp [oriented], ?_⟩
  cases h : o i <;> simp [oriented, h]

/-- **2. For one reading it is the rule of one completed run:** `eps` for each output that reads marked, less `n eps`,
half of the whole bill. So a family is read by no new rule. -/
theorem of_one_it_is_the_bill_less_half_the_whole (eps : ℝ) (z : Outs n) :
    familyReading eps [z] = eps * (marked z).card - eps * (2 * n) / 2 := by
  have h : (∑ i, (oriented [z] i : ℝ)) = 2 * (marked z).card - 2 * n := by
    have e : ∀ i : Rd n, (oriented [z] i : ℝ) = 2 * (if z i = true then 1 else 0) - 1 := fun i => by
      cases h : z i <;> simp [oriented, h] ; norm_num
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, marked, Finset.card_filter,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, mul_one]
    push_cast; ring
  rw [familyReading, h]; ring

theorem families_side_by_side_add (eps : ℝ) (L L' : List (Outs n)) :
    familyReading eps (L ++ L') = familyReading eps L + familyReading eps L' := by
  simp only [familyReading, fun i => (the_installed_sentence L L' (fun _ => true) i).1, Int.cast_add, Finset.sum_add_distrib]
  ring

/-- 3. No other reading of families has that value on one and reads families side by side as their sum. -/
theorem no_other_reading (eps : ℝ) (R : List (Outs n) → ℝ) (one : ∀ z, R [z] = familyReading eps [z])
    (add : ∀ L L', R (L ++ L') = R L + R L') : R = familyReading eps := by
  funext L
  have r0 : R [] = 0 := by have := add [] []; simp at this; exact this
  induction L with
  | nil => rw [r0]; simp [familyReading, oriented]
  | cons z L ih => rw [← List.singleton_append, add, families_side_by_side_add, one, ih]

theorem ends_read (eps : ℝ) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e) (E P : List (Outs n)) :
    familyReading eps (ends T E P) = (E.map fun e => (P.map fun p => eps * score (phases e) (phases p)).sum).sum := by
  have z : familyReading eps ([] : List (Outs n)) = 0 := by simp [familyReading, oriented]
  have one : ∀ e, familyReading eps (P.map (doneTo (T e))) = (P.map fun p => eps * score (phases e) (phases p)).sum := by
    intro e
    induction P with
    | nil => simpa using z
    | cons p P ih =>
        rw [List.map_cons, ← List.singleton_append, families_side_by_side_add, ih, List.map_cons, List.sum_cons,
          of_one_it_is_the_bill_less_half_the_whole, what_reads_marked_at_the_end _ _ _ (hT e),
          the_score_counts_what_is_read_alike]
        ring
  induction E with
  | nil => simpa [ends] using z
  | cons e E ih =>
      rw [show ends T (e :: E) P = P.map (doneTo (T e)) ++ ends T E P from List.flatMap_cons, families_side_by_side_add, one, ih]
      rfl

/-- The oriented multiplicities of a family are its number, and its number is they. -/
theorem the_counts_are_the_number (L : List (Outs n)) (r : Fin n) :
    ((oriented L (r, false) : ℂ) + (oriented L (r, true) : ℂ) * Complex.I) = -(1 + Complex.I) * famNum L r := by
  induction L with
  | nil => simp [oriented, famNum]
  | cons z L ih =>
      have a : ∀ i, oriented (z :: L) i = (if z i then (1 : ℤ) else -1) + oriented L i := fun i => rfl
      have b : famNum (z :: L) r = phases z r + famNum L r := rfl
      rw [a, a, b, mul_add, ← ih]
      unfold phases
      cases z (r, false) <;> cases z (r, true) <;> simp [ph] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem same_counts_iff_same_number (L L' : List (Outs n)) :
    (∀ i, oriented L i = oriented L' i) ↔ famNum L = famNum L' := by
  have ne : -(1 + Complex.I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  constructor
  · intro h; funext r
    refine mul_left_cancel₀ ne ?_
    rw [← the_counts_are_the_number, ← the_counts_are_the_number, h, h]
  · intro h i
    obtain ⟨r, b⟩ := i
    have e := (the_counts_are_the_number L r).trans ((by rw [h]) : _ = -(1 + Complex.I) * famNum L' r)
    rw [← the_counts_are_the_number L' r] at e
    have re := congrArg Complex.re e
    have im := congrArg Complex.im e
    simp at re im
    cases b
    · exact_mod_cast re
    · exact_mod_cast im

section Any

variable {Q : Type*}

/-- **4. K1 on what the author means by merging.** Let every full reading be read on some object, as on every occupant of
row 4051, and let `c` be positive. For any choice of tests:
* of one test with one preparation, the merged score is `c` times the occupant's score of their readings;
* it is the same whichever test of each object is run;
* two families of tests side by side score the sum of their scores with every family of preparations, and two families
  of preparations the sum with every family of tests;
* K1 holds of it as Paper 5 asks: one completed ordered score, one exchange of the two roles, and a faithful nonnegative
  diagonal, on spaces built from the score alone;
* two families of preparations are one to every test exactly when their oriented multiplicities are the same. -/
theorem K1_on_merged_families (rd : Q → Outs n) (met : ∀ v : Outs n, ∃ x, rd x = v) (c : ℝ) (hc : 0 < c)
    (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e) :
    (∀ e p : Q, mergedOn rd c T [e] [p] = c * score (phases (rd e)) (phases (rd p))) ∧
    (∀ T' : Outs n → List (Hold n), (∀ e, Tests (T' e) e) → mergedOn rd c T' = mergedOn rd c T) ∧
    (∀ E E' P : List Q, mergedOn rd c T (E ++ E') P = mergedOn rd c T E P + mergedOn rd c T E' P ∧
      mergedOn rd c T P (E ++ E') = mergedOn rd c T P E + mergedOn rd c T P E') ∧
    K1Holds (mergedOn rd c T) ∧
    ∀ P P' : List Q, (∀ e : Q, mergedOn rd c T [e] P = mergedOn rd c T [e] P') ↔
      ∀ i, oriented (P.map rd) i = oriented (P'.map rd) i := by
  let F : (Fin n → ℂ) → (Fin n → ℂ) → ℝ := fun x y => c * score x y
  have b0 := the_score_is_bilinear (n := n)
  have bil : IsBilinear F := ⟨fun x y z => by simp only [F, b0.1]; ring, fun r x y => by simp only [F, b0.2.1]; ring,
    fun x y z => by simp only [F, b0.2.2.1]; ring, fun r x y => by simp only [F, b0.2.2.2]; ring⟩
  have can : ∀ {t : ℝ}, c * t = 0 → t = 0 := fun h => (mul_eq_zero.1 h).resolve_left hc.ne'
  have non : IsNondegenerate F := ⟨fun x h => the_score_is_nondegenerate.1 x fun y => can (h y),
    fun y h => the_score_is_nondegenerate.2 y fun x => can (h x)⟩
  have diag : ∀ x, 0 ≤ F x x ∧ (F x x = 0 → x = 0) := fun x =>
    ⟨mul_nonneg hc.le (the_diagonal_is_faithful_and_nonnegative.1 x), fun h => score_self_eq_zero x (can h)⟩
  have sym : ∀ x y, F x y = F y x := fun x y => by
    simp only [F]; rw [score_eq, score_eq]
    exact congrArg (c * ·) (Finset.sum_congr rfl fun i _ => term_symm _ _)
  have z0 : ∀ x, F x 0 = 0 := fun x => by simpa using bil.2.2.2 0 x 0
  have z1 : ∀ x, F 0 x = 0 := fun x => by simpa using bil.2.1 0 0 x
  have right : ∀ x (P : List (Outs n)), F x (famNum P) = (P.map fun p => F x (phases p)).sum := by
    intro x P
    induction P with
    | nil => exact z0 x
    | cons p P ih => rw [show famNum (p :: P) = phases p + famNum P from rfl, bil.2.2.1, ih]; rfl
  have left : ∀ (E : List (Outs n)) y, F (famNum E) y = (E.map fun e => F (phases e) y).sum := by
    intro E y
    induction E with
    | nil => exact z1 y
    | cons e E ih => rw [show famNum (e :: E) = phases e + famNum E from rfl, bil.1, ih]; rfl
  have form : ∀ T : Outs n → List (Hold n), (∀ e, Tests (T e) e) → ∀ E P : List Q,
      mergedOn rd c T E P = F (famNum (E.map rd)) (famNum (P.map rd)) := by
    intro T hT E P
    unfold mergedOn
    rw [ends_read _ T hT, left]
    simp only [right]; rfl
  have cat : ∀ E E' : List Q, famNum ((E ++ E').map rd) = famNum (E.map rd) + famNum (E'.map rd) :=
    fun E E' => by simp [famNum]
  refine ⟨fun e p => ?_, fun T' hT' => ?_, fun E E' P => ?_, ?_, fun P P' => ?_⟩
  · rw [form T hT]; simp [famNum, F]
  · funext E P; rw [form T' hT', form T hT]
  · rw [form T hT, form T hT, form T hT, form T hT, form T hT, form T hT, cat]
    exact ⟨bil.1 _ _ _, bil.2.2.1 _ _ _⟩
  · have e : mergedOn rd c T = fun E P => F (famNum (E.map rd)) (famNum (P.map rd)) :=
      funext fun E => funext fun P => form T hT E P
    rw [e]
    refine a_score_read_by_classes_that_span_meets_K1 (fun L : List Q => famNum (L.map rd)) ?_ F bil non sym diag
    refine top_unique (full_readings_span.symm.le.trans (Submodule.span_mono ?_))
    rintro _ ⟨o, rfl⟩
    obtain ⟨x, hx⟩ := met o
    exact ⟨[x], by simp [famNum, hx]⟩
  · rw [same_counts_iff_same_number]
    constructor
    · intro h
      let B := asMap F bil
      have k : Submodule.span ℝ (Set.range (phases : Outs n → Fin n → ℂ)) ≤
          LinearMap.ker (B.flip (famNum (P.map rd) - famNum (P'.map rd))) := by
        rw [Submodule.span_le]
        rintro _ ⟨o, rfl⟩
        obtain ⟨x, hx⟩ := met o
        have := h x
        rw [form T hT, form T hT] at this
        have one : famNum ([x].map rd) = phases o := by simp [famNum, hx]
        rw [one] at this
        change B (phases o) (_ - _) = 0
        rw [map_sub, sub_eq_zero]
        exact this
      exact sub_eq_zero.1 (non.2 _ fun w => k (by rw [full_readings_span]; trivial))
    · intro h e
      rw [form T hT, form T hT, h]

end Any

variable (m : Made) (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

/-- **5. Until the end is read no record says which was which.** Each member's run, its preparation from the seat and
then the test, keeps no record, pays nothing, and ends where its reading is a member of the family of ends. -/
theorem no_record_says_which (T : Outs n → List (Hold n)) (E P : List (Bare m n)) (z : Outs n)
    (hz : z ∈ ends T (E.map (reads m)) (P.map (reads m))) :
    ∃ e ∈ E, ∃ p ∈ P, ∃ (l : List (Hold n)) (y : StM m n),
      Executes (stepM m) (after (l ++ T (reads m e)) (Word.nil n)) (seatM m n) y ∧ y.2 = ∅ ∧
      readAgainst (m.outs n y.1) = z ∧ doneTo l (fun _ => true) = reads m p ∧
      drawn (after (l ++ T (reads m e)) (Word.nil n)) = ∅ ∧
      calibration eps n (resource n ⟨n, after (l ++ T (reads m e)) (Word.nil n)⟩) = 0 := by
  obtain ⟨a, ha, hz⟩ := List.mem_flatMap.1 hz
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
  obtain ⟨y, h1, h2, h3⟩ := holds_run m ([fromSeat (reads m p)] ++ T (reads m e)) (seatM m n) rfl
  have d : drawn (after ([fromSeat (reads m p)] ++ T (reads m e)) (Word.nil n)) = ∅ := after_draws _ _
  have s : doneTo [fromSeat (reads m p)] (fun _ => true) = reads m p := every_reading_is_reached_from_the_seat _
  refine ⟨e, he, p, hp, [fromSeat (reads m p)], y, h3 (Word.nil n) y rfl, h1, ?_, s, d, by rw [bill, d]; simp⟩
  rw [h2, show readAgainst (m.outs n (seatM m n).1) = fun _ => true from funext fun o => seatM_reads m n o]
  show doneTo _ ((fromSeat (reads m p)).act fun _ => true) = _
  rw [every_reading_is_reached_from_the_seat]
  rfl

/-- **6. K1 on the rebuilt occupant, with its preparations, its tests and its merging all run on its own context.**
Of one test with one preparation, the merged score is the score that the occupant's own kept records give, which is the
bill of one completed run less half of the whole bill (file 1, 8). It adds on both sides, K1 holds of it as Paper 5
asks, and two families are one to every test exactly when their oriented multiplicities are the same. -/
theorem K1_on_the_rebuilt_occupant_run_and_merged (heps : 0 < eps) (hn : 1 ≤ n) (T : Outs n → List (Hold n))
    (hT : ∀ e, Tests (T e) e) :
    (∀ e p : Bare m n, mergedScore m eps T [e] [p] =
      theScore m eps C hC (APFB01.physicalClass _ e.1) (APFB01.physicalClass _ p.1)) ∧
    (∀ e p : Bare m n, mergedScore m eps T [e] [p] =
      (calibration eps n (resource n ⟨n, testWord (T (reads m e)) (marked (doneTo (T (reads m e)) (reads m p)))⟩) : ℝ) -
        (calibration eps n (resource n (whole n).val) : ℝ) / 2) ∧
    (∀ E E' P : List (Bare m n), mergedScore m eps T (E ++ E') P = mergedScore m eps T E P + mergedScore m eps T E' P ∧
      mergedScore m eps T P (E ++ E') = mergedScore m eps T P E + mergedScore m eps T P E') ∧
    K1Holds (mergedScore m eps T) ∧
    ∀ P P' : List (Bare m n), (∀ e : Bare m n, mergedScore m eps T [e] P = mergedScore m eps T [e] P') ↔
      ∀ i, oriented (P.map (reads m)) i = oriented (P'.map (reads m)) i := by
  have met : ∀ v : Outs n, ∃ x : Bare m n, reads m x = v := fun v => by
    obtain ⟨x, _, hx⟩ := every_combination m n v
    exact ⟨⟨(x, ∅), rfl⟩, hx⟩
  obtain ⟨a, _, b, k, i⟩ := K1_on_merged_families (reads m) met (eps : ℝ) (by exact_mod_cast heps) T hT
  have s : ∀ e p : Bare m n, mergedScore m eps T [e] [p] =
      theScore m eps C hC (APFB01.physicalClass _ e.1) (APFB01.physicalClass _ p.1) := fun e p => by
    rw [theScore_eq m eps C hC heps hn]; exact a e p
  exact ⟨s, fun e p => (s e p).trans
    (the_score_is_the_bill_of_one_completed_run m eps C hC heps hn e.1 p.1 _ (hT (reads m e))), b, k, i⟩

end APFSib.K1Experiments
