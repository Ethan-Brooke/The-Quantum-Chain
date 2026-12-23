/-
name: APFSib_K2_on_the_rebuilt_occupant_every_merged_score_is_one_run_with_one_bill_when_the_members_are_held_side_by_side_on_rings_of_their_own
title: K2 on the rebuilt occupant: every merged score is one run with one bill, when the members are held side by side on rings of their own
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet 00d4eba26, 22 December 2026, on the author's words to her of 10:03, "Yes", and 10:13, "Do we want to fix the one thing she may push on";
 research, not reviewed by the Auditor, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 Hold the members' preparations side by side, each on its own n rings of one context, with one reference ring for all. Run each member on its
 own rings, and draw what then reads marked.
 1. every_merged_score_is_one_run: that is one process of the occupant. It keeps no record until it draws, and is inside the capacity. Its bill,
    less half of its own whole bill, is the completed merged score, for every family of tests, runs and preparations.
 2. For one preparation, and as many runs as the question's reference, what a question returns is that one run's bill over its whole bill.
 3. For merged preparations it compares two such runs: the question asked, and the same question with nothing done.
 4. a_merged_preparation_is_no_mean_of_single_ones: on two rings a merged preparation returns nought to a run to which every single preparation
    returns a half.
 5. one_output_alone_reads_no_effect: after one knock of every ring every state returns a half, while one output drawn alone pays all of its cost
    or none.
note: Sib: k members take k times n rings, a larger context of the same occupant; the scores and K2's clauses stay on the n rings. For merged preparations two bills are compared, and no one bill's share is the number. K2 is not marked discharged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ManyReadingsHeldSideBySideOnRingsOfTheirOwnAndTheOneRunThatDoesThemAll
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_with_each_question_carrying_its_own_fixed_reference_so_what_is_returned_is_of_the_merged_classes
import Definitions.Def_APFSib_AQuestionsOwnReferenceWhatIsPaidAndReturnedAgainstItAndItsEffect

set_option autoImplicit false

namespace APFSib.K2OneRun

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose

variable {n : ℕ}

theorem left_acts {a b : ℕ} (h : Hold a) (p : Outs a) (q : Outs b) : (left b h).act (beside p q) = beside (h.act p) q := by
  funext x; obtain ⟨r, y⟩ := x
  refine Fin.addCases (fun i => ?_) (fun i => ?_) r <;> simp [Hold.act, mono, beside, left, -Fin.natAdd_eq_addNat]

theorem right_acts {a b : ℕ} (h : Hold b) (p : Outs a) (q : Outs b) : (right a h).act (beside p q) = beside p (h.act q) := by
  funext x; obtain ⟨r, y⟩ := x
  refine Fin.addCases (fun i => ?_) (fun i => ?_) r <;> simp [Hold.act, mono, beside, right, -Fin.natAdd_eq_addNat]

theorem left_run {a b : ℕ} (l : List (Hold a)) (p : Outs a) (q : Outs b) :
    doneTo (l.map (left b)) (beside p q) = beside (doneTo l p) q := by
  induction l generalizing p with
  | nil => rfl
  | cons h l ih => show doneTo (l.map (left b)) ((left b h).act (beside p q)) = _; rw [left_acts, ih]; rfl

theorem right_run {a b : ℕ} (l : List (Hold b)) (p : Outs a) (q : Outs b) :
    doneTo (l.map (right a)) (beside p q) = beside p (doneTo l q) := by
  induction l generalizing q with
  | nil => rfl
  | cons h l ih => show doneTo (l.map (right a)) ((right a h).act (beside p q)) = _; rw [right_acts, ih]; rfl

theorem marked_beside {a b : ℕ} (p : Outs a) (q : Outs b) : (marked (beside p q)).card = (marked p).card + (marked q).card := by
  simp only [marked, Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_add]
  simp [beside, -Fin.natAdd_eq_addNat]

theorem rings_eq (k : ℕ) : rings n k = k * n := by
  induction k with
  | zero => simp [rings]
  | succ k ih => rw [rings, ih]; ring

/-- Each member is run on its own rings and none disturbs another. -/
theorem the_members_run_side_by_side : ∀ L : Members n, doneTo (allRuns L) (start L) = finish L
  | [] => rfl
  | b :: L => by
      show doneTo (b.1.map (left (rings n L.length)) ++ (allRuns L).map (right n)) (beside b.2 (start L)) = beside _ (finish L)
      rw [doneTo_append, left_run, right_run, the_members_run_side_by_side L]

theorem marked_finish : ∀ L : Members n, (marked (finish L)).card = (L.map fun b => (marked (doneTo b.1 b.2)).card).sum
  | [] => by
      rw [List.map_nil, List.sum_nil, Finset.card_eq_zero]
      exact Finset.eq_empty_of_forall_notMem fun x _ => x.1.elim0
  | b :: L => by
      show (marked (beside (doneTo b.1 b.2) (finish L))).card = _
      rw [marked_beside, marked_finish L, List.map_cons, List.sum_cons]

theorem membersOf_ends (T : Outs n → List (Hold n)) (E : List (Outs n)) (S : List (List (RMove n))) (P : List (Outs n)) :
    (membersOf T E S P).map (fun b => doneTo b.1 b.2) = endsOf T E S P := by
  simp [membersOf, endsOf, List.map_flatMap, Function.comp_def]

theorem family_by_marks (eps : ℝ) (Z : List (Outs n)) :
    familyReading eps Z = eps * ((Z.map fun z => (marked z).card).sum : ℕ) - eps * (Z.length * n) := by
  induction Z with
  | nil => simp [familyReading, oriented]
  | cons z Z ih =>
      rw [← List.singleton_append, families_side_by_side_add, ih, of_one_it_is_the_bill_less_half_the_whole]
      simp only [List.singleton_append, List.map_cons, List.sum_cons, List.length_cons]
      push_cast; ring

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g) (T : Outs n → List (Hold n))

include hC in
/-- **1. Every completed merged score is the bill of one completed run, less half of its whole bill.** Hold all the members'
preparations side by side in one context, with one reference ring. Run each member on its own rings, and draw what then
reads marked. That is one process of the context: it is there from that state, it keeps no record until it draws, it is
inside the capacity, and at its end it has drawn those outputs and no others. Its bill, less half of the whole bill of that
context, is the completed score of the family of tests, runs and preparations. -/
theorem every_merged_score_is_one_run (E : List (Outs n)) (S : List (List (RMove n))) (P : List (Outs n)) :
    let L := membersOf T E S P
    let g := rings n L.length
    let D := marked (doneTo (allRuns L) (start L))
    (∃ x : StM m g, x.2 = ∅ ∧ readAgainst (m.outs g x.1) = start L) ∧
      (∀ x : StM m g, x.2 = ∅ → readAgainst (m.outs g x.1) = start L →
        (∃ z y : StM m g, z.2 = ∅ ∧ Executes (stepM m) (after (allRuns L) (Word.nil g)) x z ∧
          Executes (stepM m) (testWord (allRuns L) D) x y ∧ y.2 = D) ∧ CtM m e C g x ⟨g, testWord (allRuns L) D⟩) ∧
      runScore (e : ℝ) T E S P = oneBill e T E S P - oneWhole e T E S P / 2 := by
  intro L g D
  refine ⟨?_, fun x hx hr => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := m.every g (place (start L))
    exact ⟨(x, ∅), rfl, by rw [hx, every_combination_is_held]⟩
  · have h := the_completed_run m e C hC (allRuns L) x hx
    rw [hr] at h
    obtain ⟨⟨z, y, h1, h2, h3, h4, _⟩, h5, _⟩ := h
    exact ⟨⟨z, y, h1, h2, h3, h4⟩, h5⟩
  · have b : oneBill e T E S P = e * ((L.map fun b => (marked (doneTo b.1 b.2)).card).sum : ℕ) := by
      show ((calibration e g (resource g ⟨g, testWord (allRuns L) D⟩) : NNReal) : ℝ) = _
      rw [bill, testWord_draws, ← marked_finish, ← the_members_run_side_by_side]; push_cast; rfl
    have w : oneWhole e T E S P = 2 * (e * (L.length * n)) := by
      show ((calibration e g (resource g (whole g).val) : NNReal) : ℝ) = _
      rw [the_whole_reading_costs_two_epsilon_a_ring, show g = L.length * n from rings_eq _]; push_cast; ring
    have k : (L.map fun b => (marked (doneTo b.1 b.2)).card) = (endsOf T E S P).map fun z => (marked z).card := by
      rw [← membersOf_ends, List.map_map]; rfl
    have len : (endsOf T E S P).length = L.length := by rw [← membersOf_ends, List.length_map]
    rw [b, w, k, runScore, family_by_marks, len]; ring

variable (hT : ∀ o, Tests (T o) o)

theorem membersOf_length (E : List (Outs n)) (S : List (List (RMove n))) (P : List (Outs n)) :
    (membersOf T E S P).length = E.length * (S.length * P.length) := by
  simp [membersOf, List.length_flatMap]

include hC hT in
/-- **2. For one preparation, a question to a family of runs is a share of one whole bill.** Hold as many makings of `p` side
by side as the family has runs, do each run on its own making, and test each for `p`. That is one run, and what the question
returns is its bill over the whole bill of its context. -/
theorem a_question_to_one_preparation_is_the_share_of_one_bill (S : List (List (RMove n))) (p : Outs n) :
    shareAt (e : ℝ) T S.length [p] S = oneBill e T [p] S [p] / oneWhole e T [p] S [p] := by
  have s := (every_merged_score_is_one_run (Made.mk (fun g => Outs (g + 1)) (fun _ x => x) (fun _ h x => h.act x)
    (fun _ _ _ => rfl) fun _ o => ⟨o, rfl⟩) e C hC T [p] S [p]).2.2
  have w : oneWhole e T [p] S [p] = 2 * (e * (S.length * n)) := by
    show ((calibration e _ (resource _ (whole (rings n (membersOf T [p] S [p]).length)).val) : NNReal) : ℝ) = _
    rw [the_whole_reading_costs_two_epsilon_a_ring, rings_eq, membersOf_length]; push_cast [List.length_cons, List.length_nil]; ring
  have size : twoEnded (famNum [p]) (famNum [p]) 1 = n := by
    have h := the_score_counts_what_is_read_alike p p
    have a : alike p p = 2 * n := by simp [alike, Finset.card_univ, mul_comm]
    rw [a, score_eq] at h
    simp only [famNum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, twoEnded, LinearMap.coe_mk, AddHom.coe_mk,
      one_mulVec, dotProduct, Complex.re_sum, Pi.star_apply]
    push_cast at h; linarith
  have paid : paidAt (e : ℝ) T S.length [p] S = oneBill e T [p] S [p] := by
    rw [paidAt_eq _ T hT, size, mul_add, ← runScore_eq _ T hT, s, w]; ring
  have ref : paidAt (e : ℝ) T S.length [p] (reference n S.length) = oneWhole e T [p] S [p] := by
    rw [paidAt_eq _ T hT, reference_num, map_smul, size, smul_eq_mul, w]; ring
  rw [shareAt, paid, ref]

include hC in
/-- **3. For merged preparations it is two such runs compared.** What is paid to the question is one run's bill less half of
its whole bill, and so is what it is over: the same run with the family asked about replaced by the question's own runs
that do nothing. -/
theorem a_question_to_merged_preparations_compares_two_runs (L : ℕ) (P : List (Outs n)) (S : List (List (RMove n))) :
    shareAt (e : ℝ) T L P S =
      (oneBill e T P (reference n L ++ S) P - oneWhole e T P (reference n L ++ S) P / 2) /
        (oneBill e T P (reference n L ++ reference n L) P - oneWhole e T P (reference n L ++ reference n L) P / 2) := by
  have s := fun S => (every_merged_score_is_one_run (Made.mk (fun g => Outs (g + 1)) (fun _ x => x) (fun _ h x => h.act x)
    (fun _ _ _ => rfl) fun _ o => ⟨o, rfl⟩) e C hC T P S P).2.2
  rw [← s, ← s]; rfl

/-- **4. A merged preparation is no mean of single ones.** On two rings, turn ring 0 right round. The merged preparation
whose numbers are `2` on ring 0 and nought on ring 1 returns nought. Every single preparation returns a half, and so does
every mean of them. So its number is not the share of one bill whose members each end in the test of their own preparation. -/
theorem a_merged_preparation_is_no_mean_of_single_ones : ∃ (P : Prep 2) (w : List (RMove 2)),
    stateOf P (effect w) = 0 ∧ ∀ p : Outs 2, stateOf ⟨[p], a_single_preparation_is_not_nothing one_le_two p⟩ (effect w) = 1 / 2 := by
  let P : List (Outs 2) := [fun _ => false, fun x => decide (x.1 = 1)]
  have hP : famNum P = ![2, 0] := by
    funext r; fin_cases r
    · simp [P, famNum, phases, ph]; norm_num
    · simp [P, famNum, phases, ph]
  have h0 : famNum P ≠ 0 := by
    rw [hP]; intro h; have := congrFun h 0; simp at this
  have hw : ract [RMove.knock (0 : Fin 2), RMove.knock 0] = !![-1, 0; 0, 1] := by
    rw [show [RMove.knock (0 : Fin 2), RMove.knock 0] = List.replicate 2 (RMove.knock 0) from rfl, knocks_of_one_ring]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Function.update]
  have adj : (!![(-1 : ℂ), 0; 0, 1])ᴴ = !![-1, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have eff : effect [RMove.knock (0 : Fin 2), RMove.knock 0] = !![0, 0; 0, 1] := by
    rw [effect, hw, adj]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  refine ⟨⟨P, h0⟩, [RMove.knock (0 : Fin 2), RMove.knock 0], ?_, fun p => ?_⟩
  · rw [eff]; simp [stateOf, twoEnded, hP, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  · have u : ∀ r, star (phases p r) * phases p r = 1 := fun r => by
      unfold phases; cases p (r, false) <;> cases p (r, true) <;> simp [ph]
    have a : twoEnded (phases p) (phases p) 1 = 2 := by
      simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk, one_mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply, u]; norm_num
    have b : twoEnded (phases p) (phases p) !![0, 0; 0, 1] = 1 := by
      have : star (phases p) ⬝ᵥ (!![(0 : ℂ), 0; 0, 1] *ᵥ phases p) = star (phases p 1) * phases p 1 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]
      rw [this, u]; simp
    rw [eff]
    simp only [stateOf, show famNum [p] = phases p by simp [famNum], LinearMap.smul_apply, a, b, smul_eq_mul]; norm_num

/-- **5. One output drawn alone reads no effect.** Knock every ring read once. The effect of that run is half the unit, so
every state returns a half to it. An output drawn alone after it reads marked or does not, so it pays its whole cost or
nothing, and never a half. A run's effect is only its self-adjoint part, and one output alone reads the other part too. -/
theorem one_output_alone_reads_no_effect : ∃ w : List (RMove n), effect w = (1 / 2 : ℝ) • 1 ∧ (∀ P : Prep n, stateOf P (effect w) = 1 / 2) ∧
    ∀ (p : Outs n) (i : Rd n), ((if doneTo (holdsOf w) p i = true then 1 else 0) : ℝ) ≠ 1 / 2 := by
  obtain ⟨w, hw⟩ := turns_after_an_exchange_are_a_run (fun _ : Fin n => 1) 1
  have h : ract w = Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hw, P_one', Matrix.mul_one]; ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have e : effect w = (1 / 2 : ℝ) • 1 := by
    rw [effect, h, conjTranspose_smul, conjTranspose_one]
    rw [show Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) + star Complex.I • 1 = 0 by rw [← add_smul]; simp, smul_zero, add_zero]
  refine ⟨w, e, fun P => ?_, fun p i => by split_ifs <;> norm_num⟩
  have one : stateOf P 1 = 1 := by simp only [stateOf, LinearMap.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ (size_pos P).ne'
  rw [e, map_smul, one]; simp

end APFSib.K2OneRun
