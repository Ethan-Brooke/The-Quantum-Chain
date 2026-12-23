/-
name: APFSib_K2_on_the_rebuilt_occupant_with_each_question_carrying_its_own_fixed_reference_so_what_is_returned_is_of_the_merged_classes
title: K2 on the rebuilt occupant, with each question carrying its own fixed reference, so what is returned is of the merged classes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet 5f45e4a27, 22 December 2026, on the author's word to her of 10:03, "Yes", to working on K2's main weak spot, and on Auditor 281;
 research, not reviewed by the Auditor, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 A question has a reference L of its own: L runs that do nothing, drawn beside the family asked about. What it returns is the completed score of
 the two together, over the same score when the family too is L runs that do nothing.
 1. a_question_descends: strongly equivalent families, between any closed families, on preparations with the same joint counts, pay the same,
    return the same, and have one effect.
 2. where_a_question_may_be_asked: it returns between nought and one on every family of preparations exactly when its effect lies between nought
    and the unit; and so it is whenever the family is strongly equivalent to one of at most L runs.
 3. For one preparation and a family of L runs, what is paid is the bills of those L completed runs over L whole bills.
 4. The Auditor's two families return alike to every question.
 5. Against one, the effects are the single runs'; against L, means of L runs' effects.
 6. K2's clauses joined again with this in place of row 4141's return.
note: Sib: a family of runs is not one run; on merged preparations the question is read by completed merged scores; effect saturation is not claimed. The Auditor's first route. One bound variable is renamed Un. Research, not reviewed. K2 is not marked discharged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AQuestionsOwnReferenceWhatIsPaidAndReturnedAgainstItAndItsEffect
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_one_loop_from_the_seat_with_one_close_reads_every_runs_effect_at_every_single_preparations_state
import Definitions.Def_APFSib_TheLoopThroughAPreparationAndBackAndTheFixedComparisonOfTwoMakings

set_option autoImplicit false

namespace APFSib.K2FixedClose

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant

open scoped ComplexOrder

variable {n : ℕ}

theorem reference_num (L : ℕ) : runNum (reference n L) = (L : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  induction L with
  | zero => simp [reference, runNum]
  | succ L ih =>
      rw [reference, List.replicate_succ, show runNum (([] : List (RMove n)) :: List.replicate L []) = ract [] + runNum (reference n L) from rfl,
        ih, show ract ([] : List (RMove n)) = 1 from rfl]
      push_cast; module

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

include hT in
theorem paidAt_eq (L : ℕ) (P : List (Outs n)) (S : List (List (RMove n))) :
    paidAt eps T L P S = eps * (L * twoEnded (famNum P) (famNum P) 1 + twoEnded (famNum P) (famNum P) (runNum S)) := by
  rw [paidAt, runScore_eq eps T hT, runNum_append, reference_num, map_add, map_smul, smul_eq_mul]

include heps hT in
/-- **1. What a question returns descends.** Families of runs that are strongly equivalent, put to the same question after
any closed prefix and before any closed suffix, on families of preparations with the same oriented multiplicities, pay the
same, return the same, and have one effect. -/
theorem a_question_descends (L : ℕ) (S S' : List (List (RMove n))) (h : StrongEq eps T S S') (P P' : List (Outs n))
    (hP : ∀ i, oriented P i = oriented P' i) :
    paidAt eps T L P S = paidAt eps T L P' S' ∧ shareAt eps T L P S = shareAt eps T L P' S' ∧ effectAt L S = effectAt L S' ∧
      ∀ V Un, shareAt eps T L P (through V S Un) = shareAt eps T L P' (through V S' Un) := by
  have k : runNum S = runNum S' := (strongly_equivalent_exactly_when_scored_alike eps heps T hT S S').2.1 h
  have kP : famNum P = famNum P' := (same_counts_iff_same_number _ _).1 hP
  have pay : ∀ A B : List (List (RMove n)), runNum A = runNum B → paidAt eps T L P A = paidAt eps T L P' B := fun A B hAB => by
    rw [paidAt_eq eps T hT, paidAt_eq eps T hT, hAB, kP]
  refine ⟨pay _ _ k, ?_, by rw [effectAt, effectAt, k], fun V Un => ?_⟩
  · rw [shareAt, shareAt, pay _ _ k, pay _ _ rfl]
  · rw [shareAt, shareAt, pay (through V S Un) (through V S' Un) (by rw [runNum_through, runNum_through, k]), pay _ _ rfl]

include heps hT in
/-- **2. It is the state's reading of the question's effect.** -/
theorem a_question_is_the_states_reading (L : ℕ) (hL : 1 ≤ L) (P : Prep n) (S : List (List (RMove n))) :
    0 < paidAt eps T L P.1 (reference n L) ∧ shareAt eps T L P.1 S = stateOf P (effectAt L S) := by
  have hs := size_pos P
  have l0 : (0 : ℝ) < L := by exact_mod_cast hL
  have whole : paidAt eps T L P.1 (reference n L) = eps * (2 * L * twoEnded (famNum P.1) (famNum P.1) 1) := by
    rw [paidAt_eq eps T hT, reference_num, map_smul, smul_eq_mul]; ring
  refine ⟨by rw [whole]; positivity, ?_⟩
  rw [shareAt, whole, paidAt_eq eps T hT, stateOf, effectAt, LinearMap.smul_apply, map_add, map_smul, map_smul, map_add, twoEnded_adj]
  simp only [smul_eq_mul]
  field_simp
  ring

/-- **3. Where a question may be asked.** What it returns to every family of preparations is between nought and one exactly
when its effect is between nought and the unit. That is so whenever the family is strongly equivalent to one of at most
`L` runs; so the question's domain is a matter of the merged runs, and not of their listing. -/
theorem effectAt_adj (L : ℕ) (S : List (List (RMove n))) : (effectAt L S)ᴴ = effectAt L S := by
  rw [effectAt, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_conjTranspose,
    star_trivial, star_trivial, add_comm (runNum S)ᴴ]

theorem effectAt_of_few (L : ℕ) (S : List (List (RMove n))) (hS : S.length ≤ L) (hL : 1 ≤ L) :
    (effectAt L S).PosSemidef ∧ (1 - effectAt L S).PosSemidef := by
  have l0 : (0 : ℝ) < L := by exact_mod_cast hL
  have sum : ∀ (f : List (RMove n) → Matrix (Fin n) (Fin n) ℂ) (S : List (List (RMove n))), (∀ w, (f w).PosSemidef) →
      ((S.map f).sum).PosSemidef := by
    intro f S hf
    induction S with
    | nil => simpa using PosSemidef.zero
    | cons w S ih => rw [List.map_cons, List.sum_cons]; exact (hf w).add ih
  have k : ∀ S : List (List (RMove n)), (S.map effect).sum = (S.length / 2 : ℝ) • 1 + (1 / 4 : ℝ) • (runNum S + (runNum S)ᴴ) := by
    intro S
    induction S with
    | nil => simp [runNum]
    | cons w S ih =>
        rw [List.map_cons, List.sum_cons, ih, show runNum (w :: S) = ract w + runNum S from rfl, conjTranspose_add, effect]
        push_cast [List.length_cons]
        module
  have k' : ∀ S : List (List (RMove n)), (S.map fun w => 1 - effect w).sum = (S.length : ℝ) • 1 - (S.map effect).sum := by
    intro S
    induction S with
    | nil => simp
    | cons w S ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]; push_cast [List.length_cons]; module
  have r0 : (0 : ℝ) ≤ (L - S.length) / 2 := by
    have : (S.length : ℝ) ≤ L := by exact_mod_cast hS
    linarith
  have q : (0 : ℝ) ≤ 1 / L := by positivity
  have a : effectAt L S = (1 / L : ℝ) • ((((L - S.length) / 2 : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℂ) + (S.map effect).sum) := by
    have a1 : (1 / L : ℝ) * ((L - S.length) / 2 + S.length / 2) = 1 / 2 := by field_simp; ring
    have a2 : (1 / L : ℝ) * (1 / 4) = 1 / (4 * L) := by field_simp
    rw [k, effectAt, ← add_assoc, ← add_smul]
    conv_rhs => rw [smul_add, smul_smul, smul_smul, a1, a2]
  have b : 1 - effectAt L S = (1 / L : ℝ) • ((((L - S.length) / 2 : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℂ) + (S.map fun w => 1 - effect w).sum) := by
    rw [k', a, sub_eq_iff_eq_add, ← smul_add,
      show ((L - S.length) / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) + ((S.length : ℝ) • 1 - (S.map effect).sum) +
        (((L - S.length) / 2 : ℝ) • 1 + (S.map effect).sum) = (L : ℝ) • 1 by module, smul_smul, one_div_mul_cancel l0.ne', one_smul]
  exact ⟨a ▸ ((PosSemidef.one.smul r0).add (sum _ S fun w => (effect_is_between w).1)).smul q,
    b ▸ ((PosSemidef.one.smul r0).add (sum _ S fun w => (effect_is_between w).2)).smul q⟩

include heps hT in
theorem where_a_question_may_be_asked (L : ℕ) (hL : 1 ≤ L) (S : List (List (RMove n))) :
    ((∀ P : Prep n, 0 ≤ shareAt eps T L P.1 S ∧ shareAt eps T L P.1 S ≤ 1) ↔
      (effectAt L S).PosSemidef ∧ (1 - effectAt L S).PosSemidef) ∧
    ((∃ S', StrongEq eps T S S' ∧ S'.length ≤ L) → (effectAt L S).PosSemidef ∧ (1 - effectAt L S).PosSemidef) := by
  have r := fun P : Prep n => (a_question_is_the_states_reading eps heps T hT L hL P S).2
  refine ⟨⟨fun h => order_soundness.1 _ (effectAt_adj L S) fun P => by rw [← r]; exact h P, fun h P => ?_⟩, ?_⟩
  · have one : stateOf P 1 = 1 := by simp only [stateOf, LinearMap.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ (size_pos P).ne'
    have b := (preparations_determine_the_order _ h.2.1).1 h.2 P
    rw [map_sub, one] at b
    rw [r]; exact ⟨(preparations_determine_the_order _ h.1.1).1 h.1 P, by linarith⟩
  · rintro ⟨S', h, hl⟩
    rw [effectAt, (strongly_equivalent_exactly_when_scored_alike eps heps T hT S S').2.1 h, ← effectAt]
    exact effectAt_of_few L S' hl hL

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

include hC hT in
/-- **4. For one preparation the question is a share of whole bills.** Let `S` have as many runs as the question's
reference. What is paid is exactly the bills of its completed runs, each of them there and inside the capacity, and what
it is over is that many whole bills. So of two strongly equivalent families with that many runs, the bills come to the same. -/
theorem for_one_preparation_it_is_a_share_of_whole_bills (S : List (List (RMove n)))
    (x : StM m n) (hx : x.2 = ∅) :
    let p := readAgainst (m.outs n x.1)
    (∀ w ∈ S, CtM m e C n x ⟨n, testWord (holdsOf w ++ T p) (marked (doneTo (holdsOf w ++ T p) p))⟩) ∧
      paidAt (e : ℝ) T S.length [p] S = (S.map (billOf e T p)).sum ∧
      paidAt (e : ℝ) T S.length [p] (reference n S.length) = S.length * (calibration e n (resource n (whole n).val) : ℝ) ∧
      shareAt (e : ℝ) T S.length [p] S = (S.map (billOf e T p)).sum / (S.length * (calibration e n (resource n (whole n).val) : ℝ)) := by
  intro p
  have one : ∀ w, CtM m e C n x ⟨n, testWord (holdsOf w ++ T p) (marked (doneTo (holdsOf w ++ T p) p))⟩ ∧
      runScore (e : ℝ) T [p] [w] [p] = billOf e T p w - (calibration e n (resource n (whole n).val) : ℝ) / 2 := fun w =>
    (each_closed_experiment_is_one_run m e C hC T hT p w x hx).2
  have wb : (calibration e n (resource n (whole n).val) : ℝ) = 2 * (e * n) := by
    rw [the_whole_reading_costs_two_epsilon_a_ring]; push_cast; ring
  have size : twoEnded (famNum [p]) (famNum [p]) 1 = n := by
    have h := the_score_counts_what_is_read_alike p p
    have a : alike p p = 2 * n := by simp [alike, Finset.card_univ, mul_comm]
    rw [a, score_eq] at h
    simp only [famNum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, twoEnded, LinearMap.coe_mk, AddHom.coe_mk,
      one_mulVec, dotProduct, Complex.re_sum, Pi.star_apply]
    push_cast at h; linarith
  have paid : ∀ S : List (List (RMove n)), paidAt (e : ℝ) T S.length [p] S = (S.map (billOf e T p)).sum := by
    intro S
    induction S with
    | nil => rw [paidAt_eq _ T hT]; simp [runNum]
    | cons w S ih =>
        rw [paidAt_eq _ T hT, size] at ih ⊢
        have s := (one w).2
        rw [runScore_eq _ T hT, wb, show runNum [w] = ract w by simp [runNum]] at s
        rw [List.map_cons, List.sum_cons, ← ih, show runNum (w :: S) = ract w + runNum S from rfl, map_add]
        push_cast [List.length_cons]
        linarith
  have ref : paidAt (e : ℝ) T S.length [p] (reference n S.length) = S.length * (calibration e n (resource n (whole n).val) : ℝ) := by
    rw [paidAt_eq _ T hT, reference_num, map_smul, size, smul_eq_mul, wb]; ring
  exact ⟨fun w _ => (one w).1, paid S, ref, by rw [shareAt, paid, ref]⟩

include heps hT in
/-- **5. The Auditor's test (281).** Doing nothing, and doing nothing beside a run and its reverse: strongly equivalent, and
now one to every question. Asked against one, both return one. Asked against three, both return two thirds. -/
theorem the_auditors_two_families_return_alike : ∃ w : List (RMove n), ract w = -1 ∧ StrongEq eps T [[]] [[], [], w] ∧
    (∀ L, effectAt L [([] : List (RMove n))] = effectAt L [[], [], w]) ∧
    ∀ P : Prep n, (∀ L, shareAt eps T L P.1 [[]] = shareAt eps T L P.1 [[], [], w]) ∧
      shareAt eps T 1 P.1 [[], [], w] = 1 ∧ shareAt eps T 3 P.1 [[]] = 2 / 3 := by
  obtain ⟨w, hw⟩ := the_turn_right_round_is_a_run (n := n)
  have u : ract ([] : List (RMove n)) = 1 := rfl
  have a : runNum [([] : List (RMove n))] = 1 := by simp [runNum, u]
  have b : runNum [[], [], w] = 1 := by simp [runNum, u, hw]
  have h : StrongEq eps T [[]] [[], [], w] := (strongly_equivalent_exactly_when_scored_alike eps heps T hT _ _).2.2 (by rw [a, b])
  have d := fun L (P : List (Outs n)) => a_question_descends eps heps T hT L _ _ h P P fun _ => rfl
  refine ⟨w, hw, h, fun L => (d L []).2.2.1, fun P => ⟨fun L => (d L P.1).2.1, ?_, ?_⟩⟩
  · have hs := size_pos P
    rw [shareAt, paidAt_eq eps T hT, paidAt_eq eps T hT, b, reference_num, map_smul, smul_eq_mul]
    field_simp; norm_num
  · have hs := size_pos P
    rw [shareAt, paidAt_eq eps T hT, paidAt_eq eps T hT, a, reference_num, map_smul, smul_eq_mul]
    field_simp; norm_num

/-- **6. Which effects are asked.** With the reference its own, a question against one is a single run's effect, and against
`L` it is the mean of the effects of any `L` runs in the class. Every self-adjoint class of Gaussian whole numbers is asked
in some question that may be asked, as half the unit and the class over the question's reference. -/
theorem which_effects_are_asked :
    (∀ w : List (RMove n), effectAt 1 [w] = effect w) ∧
      (∀ S : List (List (RMove n)), S ≠ [] → effectAt S.length S = (1 / S.length : ℝ) • (S.map effect).sum) ∧
      ∀ A : Matrix (Fin n) (Fin n) GaussianInt, Aᴴ = A → ∃ (L : ℕ) (S : List (List (RMove n))), 1 ≤ L ∧ S.length = L ∧
        effectAt L S = (1 / 2 : ℝ) • 1 + (1 / L : ℝ) • A.map GaussianInt.toComplex := by
  refine ⟨fun w => by rw [← effectOf_one]; simp [effectAt, effectOf], fun S hS => effectOf_is_the_mean S hS, fun A hA => ?_⟩
  obtain ⟨S, h1, h2⟩ := (every_self_adjoint_class_is_run (n := n)).2 A hA
  exact ⟨S.length, S, List.length_pos_iff.2 h1, rfl, h2⟩

include hC hT in
/-- **K2's clauses on the rebuilt occupant, with every question carrying its own reference.** As `K2_on_the_rebuilt_occupant`,
with what is returned to a family of runs put right after Auditor 281. -/
theorem K2_with_a_fixed_reference (he : 0 < e) (hn : 2 ≤ n) :
    -- the closed-boundary architecture
    (∀ W : Word Fr n n, ((∀ x : StM m n, x.2 = ∅ → ∃ y, Executes (stepM m) W x y) ↔ resource n ⟨n, W⟩ = ∅) ∧
      (resource n ⟨n, W⟩ = ∅ → ∃ H : Hold (n + 1), (∀ x y : StM m n, Executes (stepM m) W x y → m.outs n y.1 = H.act (m.outs n x.1)) ∧
        (RespectsMerging H ↔ ∃ w : List (RMove n), ∀ x y : StM m n, Executes (stepM m) W x y →
          readAgainst (m.outs n y.1) = doneTo (holdsOf w) (readAgainst (m.outs n x.1))))) ∧
    -- strong contextual congruence
    (∀ S S' : List (List (RMove n)), StrongEq (e : ℝ) T S S' →
      (∀ V Un, StrongEq (e : ℝ) T (through V S Un) (through V S' Un)) ∧
        ∀ R R', StrongEq (e : ℝ) T R R' → StrongEq (e : ℝ) T (S ++ R) (S' ++ R')) ∧
    -- completed-record context totality
    (∀ w w' : List (RMove n), (∀ o p, runScore (e : ℝ) T [o] [w] [p] = runScore (e : ℝ) T [o] [w'] [p]) ↔
      ∀ (v : Word Fr n n) (x : StM m n), x.2 = ∅ →
        ((∃ y, Executes (stepM m) (after (holdsOf w) v) x y) ↔ ∃ y, Executes (stepM m) (after (holdsOf w') v) x y)) ∧
    (∀ S S' : List (List (RMove n)), (∀ o p, runScore (e : ℝ) T [o] S [p] = runScore (e : ℝ) T [o] S' [p]) ↔
      ∀ P i, oriented (endsAfter S P) i = oriented (endsAfter S' P) i) ∧
    -- linear score separation, and the full involutive readout quotient
    (∀ X : Formal n, X ∈ nullCont (e : ℝ) T ↔ X ∈ nullScore (e : ℝ)) ∧
    (Function.Surjective (mat n) ∧ (∀ X, mat n X = 0 ↔ X ∈ nullCont (e : ℝ) T) ∧ (∀ X, mat n (walkBack n X).unop = (mat n X)ᴴ)) ∧
    -- every question descends to the strong classes, of the runs and of the preparations
    (∀ (L : ℕ) (S S' : List (List (RMove n))), StrongEq (e : ℝ) T S S' → ∀ P P' : List (Outs n), (∀ i, oriented P i = oriented P' i) →
      shareAt (e : ℝ) T L P S = shareAt (e : ℝ) T L P' S' ∧ effectAt L S = effectAt L S') ∧
    -- it is the state's reading of its effect, and may be asked exactly where that is sound
    (∀ L, 1 ≤ L → ∀ S : List (List (RMove n)), (∀ P : Prep n, shareAt (e : ℝ) T L P.1 S = stateOf P (effectAt L S)) ∧
      ((∀ P : Prep n, 0 ≤ shareAt (e : ℝ) T L P.1 S ∧ shareAt (e : ℝ) T L P.1 S ≤ 1) ↔
        (effectAt L S).PosSemidef ∧ (1 - effectAt L S).PosSemidef) ∧
      ((∃ S', StrongEq (e : ℝ) T S S' ∧ S'.length ≤ L) → (effectAt L S).PosSemidef ∧ (1 - effectAt L S).PosSemidef)) ∧
    -- physical realization: one loop from the seat with one close; a share of whole bills; every self-adjoint class
    (∀ b w : List (RMove n), CtM m e C n (seatM m n) ⟨n, testWord (loop b w) (marked (doneTo (loop b w) fun _ => true))⟩ ∧
      (calibration e n (resource n ⟨n, testWord (loop b w) (marked (doneTo (loop b w) fun _ => true))⟩) : ℝ) /
          (calibration e n (resource n (whole n).val) : ℝ) =
        stateOf ⟨[doneTo (holdsOf b) fun _ => true], a_single_preparation_is_not_nothing (le_trans one_le_two hn) _⟩ (effectAt 1 [w])) ∧
    (∀ S : List (List (RMove n)), S ≠ [] → ∀ x : StM m n, x.2 = ∅ → let p := readAgainst (m.outs n x.1)
      shareAt (e : ℝ) T S.length [p] S = (S.map (billOf e T p)).sum / (S.length * (calibration e n (resource n (whole n).val) : ℝ))) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℂ, Aᴴ = A → A ∈ Submodule.span ℝ (Set.range fun w : List (RMove n) => effectAt 1 [w])) ∧
    -- the certain effect
    ((∀ L, 1 ≤ L → effectAt L (reference n L) = 1 ∧ ∀ P : Prep n, shareAt (e : ℝ) T L P.1 (reference n L) = 1) ∧
      (∀ E : Matrix (Fin n) (Fin n) ℂ, Eᴴ = E → (∀ P : Prep n, stateOf P E = 1) → E = 1) ∧
      ∀ p : Outs n, testWord (T p) (marked (doneTo (T p) p)) ≠ Word.nil n) ∧
    -- order soundness
    (∀ E : Matrix (Fin n) (Fin n) ℂ, Eᴴ = E → (∀ P : Prep n, 0 ≤ stateOf P E ∧ stateOf P E ≤ 1) → E.PosSemidef ∧ (1 - E).PosSemidef) ∧
    -- every state extends to a positive unital one, by one density
    ∀ L : List (Prep n), L ≠ [] → stateOfMany L 1 = 1 ∧ (∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef → 0 ≤ stateOfMany L A) ∧
      (densityOfMany L).PosSemidef ∧ (densityOfMany L).trace = 1 ∧ ∀ X, stateOfMany L X = (densityOfMany L * X).trace.re := by
  have en : (0 : ℝ) < e := by exact_mod_cast he
  have h1 : 1 ≤ n := le_trans one_le_two hn
  have one := (which_effects_are_asked (n := n)).1
  refine ⟨fun W => ⟨(a_process_follows_every_preparation_exactly_when_it_keeps_no_record m W).1,
      the_closed_processes_of_merged_families_are_the_runs m hn W⟩,
    strong_equivalence_is_a_congruence _ en T hT, completed_record_totality _ en T hT m,
    completed_record_totality_of_families _ en T hT, linear_score_separation _ en T hT,
    ⟨mat_onto, (the_closed_readout_quotient _ en T hT).2.1, the_adjoint_is_the_walk_back⟩,
    fun L S S' h P P' hP => ⟨(a_question_descends _ en T hT L S S' h P P' hP).2.1, (a_question_descends _ en T hT L S S' h P P' hP).2.2.1⟩,
    fun L hL S => ⟨fun P => (a_question_is_the_states_reading _ en T hT L hL P S).2, where_a_question_may_be_asked _ en T hT L hL S⟩,
    fun b w => by rw [one]; exact one_fixed_close m e C hC he h1 b w,
    fun S _ x hx => (for_one_preparation_it_is_a_share_of_whole_bills T hT m e C hC S x hx).2.2.2,
    fun A hA => by simp only [one]; exact every_self_adjoint_class_is_run.1 A hA,
    ⟨fun L hL => ⟨?_, fun P => ?_⟩, (the_certain_effect _ en T hT).2.2.1,
      fun p => (the_certain_effect_is_not_the_identity_channel T hT e h1 p).2.2.2.2⟩,
    order_soundness.1, fun L hL => ?_⟩
  · have l0 : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
    rw [effectAt, reference_num, conjTranspose_smul, conjTranspose_one, star_trivial, ← two_smul ℝ, smul_smul, smul_smul, ← add_smul]
    rw [show (1 / 2 : ℝ) + 1 / (4 * L) * 2 * L = 1 by field_simp; norm_num, one_smul]
  · exact div_self (a_question_is_the_states_reading _ en T hT L hL P []).1.ne'
  · obtain ⟨a, b, c, d, f, _⟩ := every_state_extends_to_a_positive_one L hL
    exact ⟨a, b, c, d, f⟩

end APFSib.K2FixedClose
