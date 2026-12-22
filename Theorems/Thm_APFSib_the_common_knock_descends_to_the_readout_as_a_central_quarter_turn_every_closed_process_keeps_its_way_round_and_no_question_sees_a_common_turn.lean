/-
name: APFSib_the_common_knock_descends_to_the_readout_as_a_central_quarter_turn_every_closed_process_keeps_its_way_round_and_no_question_sees_a_common_turn
title: The common knock descends to the readout as a central quarter turn, every closed process keeps its way round, and no question sees a common turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K3 on the rebuilt occupant, Closet 20b1b7c8e, 22 December 2026, on the author's word to him of 10:54, "K2 is discharged. Let's roll on
 k3!"; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. the_first_order_carrier, the_knock_is_the_rate_of_change: a ring's two readings settle it and one does not; the second is the first one's rate of
    change along the circle.
 2. every_closed_process_keeps_the_way_round: with two or more rings, the common knock goes through every closed process that respects merging.
    the_exchange_with_the_reference_turns_the_way_round: with one ring, the exchange with the reference ring turns it over.
 3. a_later_test_tells_the_two_paths_apart: one ring turned right round, or not, is told apart by an exchange put afterwards.
 4. the_quarter_turn_descends: the class of the common knock is central, squares to minus one, has minus itself for walk back, and is the only class
    that multiplies by i; and the runs' classes span one whole block of complex matrices.
 5. no_question_sees_a_common_turn: every question returns the same after a common turn, though a two-ended score tells it from doing nothing.
note: Two or more rings are needed for item 2, as for K2. The bound name of a matrix is written Un, as the gate asks. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_loops_are_a_group_told_apart_by_completed_scores_and_the_common_turns_they_make_come_as_near_as_wanted_to_the_whole_circle_which_single_runs_do_not
import Theorems.Thm_APFSib_a_loop_is_a_family_that_its_walk_back_undoes_to_every_completed_score_and_loops_done_one_after_another_or_walked_back_are_loops
import Definitions.Def_APFSib_TheGroupOfLoopsAFamilyTakenManyTimesAndACommonTurn
import Definitions.Def_APFSib_AFamilyWalkedBackOneFamilyAfterAnotherALoopAgainstItsReferenceAndTheTurnItMakes

set_option autoImplicit false

namespace APFSib.K3OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

theorem common_knock_num (o : Outs n) : phases (cknock o) = Complex.I • phases o := by
  funext r
  simp only [phases, cknock, Pi.smul_apply, smul_eq_mul]
  cases h1 : o (r, false) <;> cases h2 : o (r, true) <;> simp [ph, h1, h2]

/-- **1. Two numbers a ring, and no fewer: the first-order carrier.** What one output of a ring reads does not settle what
it reads after a knock. What it reads now and what it reads after one knock settle all that the ring reads, now and after
any number of knocks. -/
theorem the_first_order_carrier :
    (∀ r : Fin n, ∃ p q : Outs n, p (r, false) = q (r, false) ∧ cknock p (r, false) ≠ cknock q (r, false)) ∧
      ∀ p q : Outs n, (∀ r, p (r, false) = q (r, false) ∧ cknock p (r, false) = cknock q (r, false)) → ∀ k, cknock^[k] p = cknock^[k] q := by
  refine ⟨fun r => ⟨fun _ => false, fun x => x.2, rfl, by simp [cknock]⟩, fun p q h k => ?_⟩
  have : p = q := by
    funext x; obtain ⟨r, b⟩ := x
    have h1 := (h r).1; have h2 := (h r).2
    simp only [cknock, Bool.not_false, Bool.xor_true, Bool.not_inj_iff] at h2
    cases b
    · exact h1
    · exact h2
  rw [this]

/-- **2. The second number is the first one's rate of change.** Along the circle of common turns, the rate at which the
part read now changes, at no turn, is the part read after one knock. -/
theorem the_knock_is_the_rate_of_change (x : ℂ) :
    HasDerivAt (fun t : ℝ => (Complex.exp (t * Complex.I) * x).re) (Complex.I * x).re 0 := by
  have e : (fun t : ℝ => (Complex.exp (t * Complex.I) * x).re) = fun t : ℝ => Real.cos t * x.re - Real.sin t * x.im := by
    funext t
    rw [Complex.exp_mul_I, Complex.mul_re]
    have a : (Complex.cos t + Complex.sin t * Complex.I).re = Real.cos t := by simp; rfl
    have b : (Complex.cos t + Complex.sin t * Complex.I).im = Real.sin t := by simp; rfl
    rw [a, b]
  rw [e]
  have := ((Real.hasDerivAt_cos 0).mul_const x.re).sub ((Real.hasDerivAt_sin 0).mul_const x.im)
  exact this.congr_deriv (by simp)

/-- **3. The common knock goes through every closed process of merged families,** and so does every common turn through
every family. So no loop turns the circle over: carried round any loop, a common turn is itself, and never its reverse. -/
theorem every_closed_process_keeps_the_way_round (hn : 2 ≤ n) (H : Hold (n + 1)) (hH : RespectsMerging H) :
    (∀ o : Outs (n + 1), readAgainst (H.act (place (cknock (readAgainst o)))) = cknock (readAgainst (H.act o))) ∧
      (∀ (S : List (List (RMove n))) (z : ℂ), runNum S * (z • 1) = (z • 1) * runNum S) ∧
      ∀ L S, LoopNum (n := n) L S → ∀ z : ℂ, turnOf L S * (z • 1) * turnOf L (back S) = z • 1 := by
  obtain ⟨h1, h2⟩ := merging_is_respected_exactly_when_the_reference_stays hn H
  obtain ⟨w, hw⟩ := h2.1 (h1.1 hH)
  refine ⟨fun o => phases_tell_all ?_, fun S z => by simp, fun L S hS z => ?_⟩
  · rw [hw, hw, every_combination_is_held, common_knock_num, a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does,
      common_knock_num, mulVec_smul]
  · have := (a_loop_keeps_the_ledger_form L S hS).2.2.1
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, this]

/-- **4. The one process that would turn it over is the exchange with the reference ring.** With one ring read, exchanging it
with the reference takes its number to the mirror of its number, so a knock before it is a knock back after it. With two or
more, merging rules that exchange out (3). -/
theorem the_exchange_with_the_reference_turns_the_way_round (o : Outs 2) :
    phases (readAgainst ((⟨Equiv.swap 0 1, fun _ => false, fun _ => false⟩ : Hold 2).act o)) 0 = star (phases (readAgainst o) (0 : Fin 1)) := by
  rw [read_against, read_against, unit_of_a_hold, unit_of_a_hold]
  simp [unitOf, mul_comm]

/-- **5. The same turn in a larger context.** A common knock of a context is a common knock of each part of it. -/
theorem the_common_knock_is_each_parts {a b : ℕ} (p : Outs a) (q : Outs b) : cknock (beside p q) = beside (cknock p) (cknock q) := by
  funext x; obtain ⟨r, y⟩ := x
  refine Fin.addCases (fun i => ?_) (fun i => ?_) r <;> simp [cknock, beside, -Fin.natAdd_eq_addNat]

/-- **6. Recombination: two paths that a later test tells apart.** With two or more rings read, turn ring 0 right round, or
do nothing. An exchange of rings 0 and 1 put to both, against one, returns different numbers. So the turn of one ring
against the others is no loop that does nothing. -/
theorem a_later_test_tells_the_two_paths_apart (hn : 2 ≤ n) (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n))
    (hT : ∀ o, Tests (T o) o) : ∃ (P : List (Outs n)) (g q : List (RMove n)),
      shareAt eps T 1 (endsAfter [g] P) [q] ≠ shareAt eps T 1 (endsAfter [[]] P) [q] := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  let g : List (RMove n) := List.replicate 2 (RMove.knock i)
  let q : List (RMove n) := [RMove.exch (Equiv.swap i j)]
  let x : Fin n → ℂ := fun _ => 1
  have hx : famNum [(fun _ => false : Outs n)] = x := by funext r; simp [famNum, phases, ph, x]
  refine ⟨[fun _ => false], g, q, fun h => ?_⟩
  let y : Fin n → ℂ := Function.update x i (-1)
  have e1 : famNum (endsAfter [g] [(fun _ => false : Outs n)]) = y := by
    rw [endsAfter_num, hx, show runNum [g] = ract g by simp [runNum], knocks_of_one_ring]
    funext r
    rw [mulVec_diagonal]
    by_cases hr : r = i
    · subst hr; simp [x, y]
    · simp [x, y, Function.update, hr]
  have e2 : famNum (endsAfter [([] : List (RMove n))] [(fun _ => false : Outs n)]) = x := by
    rw [endsAfter_num, hx, show runNum [([] : List (RMove n))] = 1 by simp [runNum, ract], one_mulVec]
  have q1 : ract q = P (Equiv.swap i j) := by simp [q, ract, rmat]
  have act : ∀ v : Fin n → ℂ, ract q *ᵥ v = fun r => v (Equiv.swap i j r) := by
    intro v; rw [q1]; funext r; simp [P, Matrix.mulVec, dotProduct]
  have sizeOf : ∀ v : Fin n → ℂ, (∀ r, star (v r) * v r = 1) → twoEnded v v 1 = n := by
    intro v hv
    simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk, one_mulVec, dotProduct, Pi.star_apply, hv]; simp
  have u1 : ∀ r, star (x r) * x r = 1 := fun r => by simp [x]
  have u2 : ∀ r, star (y r) * y r = 1 := fun r => by
    by_cases hr : r = i
    · subst hr; simp [y]
    · simp [y, hr, x]
  have t1 : twoEnded x x (ract q) = n := by
    simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]; rw [act]; simp [dotProduct, x]
  have t2 : twoEnded y y (ract q) = n - 4 := by
    simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]; rw [act]
    have term : ∀ r, star y r * y (Equiv.swap i j r) = 1 - (if r = i then 2 else 0) - (if r = j then 2 else 0) := by
      intro r
      by_cases h1 : r = i
      · subst h1; rw [Equiv.swap_apply_left]; simp [y, Function.update, hij, hij.symm, x]; norm_num
      · by_cases h2 : r = j
        · subst h2; rw [Equiv.swap_apply_right]; simp [y, Function.update, hij.symm, x]; norm_num
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [y, Function.update, h1, h2, x]
    simp only [dotProduct, term, Finset.sum_sub_distrib]
    simp; ring
  have pay : ∀ E : List (Outs n), twoEnded (famNum E) (famNum E) 1 = n → shareAt eps T 1 E [q] = (n + twoEnded (famNum E) (famNum E) (ract q)) / (2 * n) := by
    intro E hE
    rw [shareAt, paidAt_eq eps T hT, paidAt_eq eps T hT, reference_num, map_smul, hE, show runNum [q] = ract q by simp [runNum]]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp; push_cast; ring
  rw [pay _ (by rw [e1]; exact sizeOf y u2), pay _ (by rw [e2]; exact sizeOf x u1), e1, e2, t1, t2] at h
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp at h
  linarith

/-- **7. The quarter turn is in the readout, central, and squares to minus one.** The common knock is a run. Its class
multiplies by `i`: it commutes with every class, its square is minus the unit, its walk back is minus it, and the readout
is closed under it. It is the only class of the readout that acts so. The runs' classes, over the reals, are the whole
readout, and that is one block of complex matrices. -/
theorem the_quarter_turn_descends (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) :
    ∃ j : List (RMove n), (∀ o, doneTo (holdsOf j) o = cknock o) ∧ mat n (run j) = Complex.I • 1 ∧
      (∀ X, run j * X - X * run j ∈ nullCont eps T) ∧ (run j * run j + 1 ∈ nullCont eps T) ∧
      ((walkBack n (run j)).unop + run j ∈ nullCont eps T) ∧ (∀ X, mat n (run j * X) = Complex.I • mat n X) ∧
      (∀ Y, mat n Y = Complex.I • 1 → Y - run j ∈ nullCont eps T) ∧
      Submodule.span ℝ (Set.range (ract (n := n))) = ⊤ := by
  have k : ∀ X, X ∈ nullCont eps T ↔ mat n X = 0 := fun X =>
    (linear_score_separation eps heps T hT X).trans (nullScore_iff eps heps X)
  obtain ⟨j, hj⟩ := turns_after_an_exchange_are_a_run (fun _ : Fin n => 1) 1
  have h : ract j = Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hj, P_one', Matrix.mul_one]; ext a b; by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  have hm : mat n (run j) = Complex.I • 1 := by rw [mat_run, h]
  refine ⟨j, fun o => phases_tell_all ?_, hm, fun X => ?_, ?_, ?_, fun X => ?_, fun Y hY => ?_, ?_⟩
  · rw [a_run_does_what_its_matrix_does, h, common_knock_num, smul_mulVec, one_mulVec]
  · rw [k, map_sub, map_mul, map_mul, hm]; simp
  · rw [k, map_add, map_mul, hm, map_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, Complex.I_mul_I]; simp
  · rw [k, map_add, the_adjoint_is_the_walk_back, hm, conjTranspose_smul, conjTranspose_one, ← add_smul]; simp
  · rw [map_mul, hm, Matrix.smul_mul, Matrix.one_mul]
  · rw [k, map_sub, hY, hm, sub_self]
  · rw [eq_top_iff]
    intro M _
    obtain ⟨X, rfl⟩ := mat_onto M
    induction every_formal_sum_is_of_runs X using Submodule.span_induction with
    | mem Y h => obtain ⟨w, rfl⟩ := h; rw [mat_run]; exact Submodule.subset_span ⟨w, rfl⟩
    | zero => simp
    | add Y Z _ _ hY hZ => rw [map_add]; exact Submodule.add_mem _ (hY trivial) (hZ trivial)
    | smul r Y _ hY => rw [map_smul]; exact Submodule.smul_mem _ _ (hY trivial)

/-- **8. No record sees a common turn, and the hold keeps it.** Put a common turn to any family of preparations: every
question then returns what it returned before. Yet unless it is no turn at all, some completed two-ended score tells it
from doing nothing. -/
theorem no_question_sees_a_common_turn (hn : 1 ≤ n) (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)
    (z : ℂ) (L : ℕ) (S : List (List (RMove n))) (hS : LoopNum L S) (hz : turnOf L S = z • 1) :
    (∀ (N : ℕ), 1 ≤ N → ∀ P : List (Outs n), famNum P ≠ 0 → ∀ Q, shareAt eps T N (endsAfter S P) Q = shareAt eps T N P Q) ∧
      (z ≠ 1 → ∃ o p, runScore eps T [o] S [p] ≠ runScore eps T [o] (reference n L) [p]) := by
  have l0 : (0 : ℝ) < L := by exact_mod_cast hS.1
  have num : runNum S = ((L : ℂ) * z) • 1 := by
    have := congrArg ((L : ℝ) • ·) hz
    simp only [turnOf, smul_smul, mul_inv_cancel₀ l0.ne', one_smul] at this
    rw [this]; ext a b; simp [Matrix.smul_apply]; ring
  have zz : ‖z‖ = 1 := a_common_turn_has_size_one hn z ⟨L, S, hS, hz⟩
  constructor
  · intro N hN P hP Q
    have sc : ∀ M : Matrix (Fin n) (Fin n) ℂ, twoEnded (famNum (endsAfter S P)) (famNum (endsAfter S P)) M = L * L * twoEnded (famNum P) (famNum P) M := by
      intro M
      rw [endsAfter_num, num, smul_mulVec, one_mulVec]
      simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]
      rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      have : star ((L : ℂ) * z) * ((L : ℂ) * z) = ((L * L : ℝ) : ℂ) := by
        have q : star z * z = 1 := by
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, zz]; norm_num
        rw [star_mul', show star (L : ℂ) = L by simp]
        calc (L : ℂ) * star z * (L * z) = L * L * (star z * z) := by ring
          _ = _ := by rw [q]; push_cast; ring
      rw [this, Complex.re_ofReal_mul]
    rw [shareAt, shareAt, paidAt_eq eps T hT, paidAt_eq eps T hT, paidAt_eq eps T hT, paidAt_eq eps T hT, sc, sc, sc]
    have ll : (L * L : ℝ) ≠ 0 := by positivity
    rw [show eps * (N * (L * L * twoEnded (famNum P) (famNum P) 1) + L * L * twoEnded (famNum P) (famNum P) (runNum Q)) =
        (L * L) * (eps * (N * twoEnded (famNum P) (famNum P) 1 + twoEnded (famNum P) (famNum P) (runNum Q))) by ring,
      show eps * (N * (L * L * twoEnded (famNum P) (famNum P) 1) + L * L * twoEnded (famNum P) (famNum P) (runNum (reference n N))) =
        (L * L) * (eps * (N * twoEnded (famNum P) (famNum P) 1 + twoEnded (famNum P) (famNum P) (runNum (reference n N)))) by ring,
      mul_div_mul_left _ _ ll]
  · intro hz1
    by_contra hall
    push Not at hall
    have k := (strongly_equivalent_exactly_when_scored_alike eps heps T hT S (reference n L))
    have e := k.2.1 (k.1.2 hall)
    rw [num, reference_num] at e
    have := congrFun (congrFun e ⟨0, hn⟩) ⟨0, hn⟩
    have c : (L : ℂ) * z = (L : ℂ) * 1 := by
      simpa only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Complex.real_smul, Complex.ofReal_natCast] using this
    exact hz1 (mul_left_cancel₀ (by exact_mod_cast (show L ≠ 0 by have := hS.1; omega)) c)

end APFSib.K3OnTheOccupant
