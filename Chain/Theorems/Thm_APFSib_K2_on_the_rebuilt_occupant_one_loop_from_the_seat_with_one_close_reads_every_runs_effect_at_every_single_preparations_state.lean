/-
name: APFSib_K2_on_the_rebuilt_occupant_one_loop_from_the_seat_with_one_close_reads_every_runs_effect_at_every_single_preparations_state
title: K2 on the rebuilt occupant: one loop from the seat with one close reads every run's effect at every single preparation's state
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet 5f45e4a27, 22 December 2026, on the author's word to her of 10:03, "Yes", to working on K2's main weak spot, and on Auditor 281;
 research, not reviewed by the Auditor, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Every hold is a run, every reading is prepared by a run from the seat, and the test of a reading is its preparation walked back.
 2. one_fixed_close: start at the seat, prepare through b, do the run w, go back through b, and draw what then reads marked. What that loop
    pays, over the whole bill, is the reading of w's effect at the state that b prepares.
 3. the_ledger_sandwich_is_run: summed over all single preparations as starts, the completed scores come to eps times 4 to the n times the
    trace of b* E b, Paper 5's sandwich.
 4. With one making and no way back, the test of one fixed object reads no effect. With two makings held together, one fixed comparison ring by
    ring reads every run's effect at every state.
note: Sib: the sum over starts is her reading of Paper 5's canonical trace ledger; the two makings use twice as many rings, a larger context, and nothing in row 4141's repair needs them. Research, not reviewed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheLoopThroughAPreparationAndBackAndTheFixedComparisonOfTwoMakings
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_the_certain_effect_what_is_returned_the_order_from_families_of_preparations_and_each_states_one_density
import Definitions.Def_APFSib_TheEffectOfARunWhatIsReturnedTheStateOfAFamilyOfPreparationsAndItsDensity

set_option autoImplicit false

namespace APFSib.K2FixedClose

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant

variable {n : ℕ}

theorem ract_back (b : List (RMove n)) : ract (rwalkBack b) = (ract b)ᴴ := by
  rw [← ractZ_map, ← ractZ_map, ← the_adjoint_of_a_runs_map_is_its_walk_back, conjTranspose_map _ toComplex_semiconj]

/-- Every hold of the rings read is done by a run. -/
theorem every_hold_is_a_run (h : Hold n) : ∃ w : List (RMove n), ∀ o, doneTo (holdsOf w) o = h.act o := by
  choose e he using fun r : Fin n => unit_is_a_power (h.b r) (h.c r)
  obtain ⟨w, hw⟩ := turns_after_an_exchange_are_a_run e h.σ
  refine ⟨w, fun o => phases_tell_all (funext fun r => ?_)⟩
  rw [a_run_does_what_its_matrix_does, hw, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, unit_of_a_hold, he]
  congr 1
  simp [P, Matrix.mulVec, dotProduct]

/-- Every reading is prepared from the seat by a run. -/
theorem every_reading_is_prepared_by_a_run (p : Outs n) : ∃ b : List (RMove n), doneTo (holdsOf b) (fun _ => true) = p := by
  obtain ⟨b, hb⟩ := every_hold_is_a_run (fromSeat p)
  exact ⟨b, (hb _).trans (every_reading_is_reached_from_the_seat p)⟩

/-- **1. The test of what was prepared is the preparation walked back.** -/
theorem the_test_is_the_preparation_walked_back (b : List (RMove n)) :
    Tests (holdsOf (rwalkBack b)) (doneTo (holdsOf b) fun _ => true) := by
  refine phases_tell_all ?_
  rw [a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does, Matrix.mulVec_mulVec, ract_back, ract_unitary, one_mulVec]

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

include hC in
/-- **2. One fixed close for every preparation.** Start at the seat, prepare through `b`, do the run `w`, go back through
`b`, and draw what then reads marked. The loop is there, inside the capacity. What it pays, over the whole bill, is the
reading of the run's effect at the state that `b` prepares. Only the preparation, and the same way back, hang on the
state. The start, the run asked about, and the close are the same for all. -/
theorem one_fixed_close (he : 0 < e) (hn : 1 ≤ n) (b w : List (RMove n)) :
    let p := doneTo (holdsOf b) fun _ => true
    let S := marked (doneTo (loop b w) fun _ => true)
    CtM m e C n (seatM m n) ⟨n, testWord (loop b w) S⟩ ∧
      (calibration e n (resource n ⟨n, testWord (loop b w) S⟩) : ℝ) / (calibration e n (resource n (whole n).val) : ℝ) =
        stateOf ⟨[p], a_single_preparation_is_not_nothing hn p⟩ (effect w) := by
  intro p S
  have seat : readAgainst (m.outs n (seatM m n).1) = fun _ => true := funext fun o => seatM_reads m n o
  have ct := (the_completed_run m e C hC (loop b w) (seatM m n) rfl).2.1
  rw [seat] at ct
  refine ⟨ct, ?_⟩
  obtain ⟨x, hx⟩ := m.every n (place p)
  have rx : readAgainst (m.outs n x) = p := by rw [hx, every_combination_is_held]
  let T : Outs n → List (Hold n) := fun o => [toSeat o]
  have hT : ∀ o, Tests (T o) o := every_reading_has_a_test
  have share := (what_one_preparation_returns_is_the_share_of_the_whole_bill T hT m e C hC he hn w (x, ∅) rfl).2
  simp only [rx] at share
  have en : (0 : ℝ) < e := by exact_mod_cast he
  have c : (marked (doneTo (holdsOf w ++ T p) p)).card = S.card := by
    show _ = (marked (doneTo (loop b w) fun _ => true)).card
    rw [loop, doneTo_append, doneTo_append, doneTo_append, what_reads_marked_at_the_end _ _ _ (hT p),
      what_reads_marked_at_the_end _ _ _ (the_test_is_the_preparation_walked_back b)]
  have cal : calibration e n (resource n ⟨n, testWord (loop b w) S⟩) =
      calibration e n (resource n ⟨n, testWord (holdsOf w ++ T p) (marked (doneTo (holdsOf w ++ T p) p))⟩) := by
    rw [bill, bill, testWord_draws, testWord_draws, c]
  rw [← effectOf_one, ← (what_is_returned_is_the_states_reading (e : ℝ) en T hT ⟨[p], a_single_preparation_is_not_nothing hn p⟩ [w] (by simp)).1,
    share, cal]

theorem runNum_back (B : List (List (RMove n))) : runNum (B.map rwalkBack) = (runNum B)ᴴ := by
  induction B with
  | nil => simp [runNum]
  | cons b B ih =>
      have c : ∀ (w : List (RMove n)) S, runNum (w :: S) = ract w + runNum S := fun _ _ => rfl
      rw [List.map_cons, c, c, ih, ract_back, conjTranspose_add]

/-- Over all single preparations, the numbers' products come to the unit. -/
theorem all_preparations_come_to_the_unit (i j : Fin n) :
    ∑ p : Outs n, star (phases p i) * phases p j = if i = j then (4 : ℂ) ^ n else 0 := by
  by_cases h : i = j
  · subst h
    have u : ∀ p : Outs n, star (phases p i) * phases p i = 1 := fun p => by
      unfold phases; cases p (i, false) <;> cases p (i, true) <;> simp [ph]
    simp only [u, Finset.sum_const, Finset.card_univ, if_true]
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, mul_one]
    push_cast; rw [mul_comm n 2, pow_mul]; norm_num
  · rw [if_neg h]
    let f : Outs n → Outs n := fun p q => if q.1 = i then !p q else p q
    have ff : ∀ p, f (f p) = p := fun p => funext fun q => by by_cases hq : q.1 = i <;> simp [f, hq]
    let F : Outs n ≃ Outs n := ⟨f, f, ff, ff⟩
    have neg : ∀ p, star (phases (F p) i) * phases (F p) j = -(star (phases p i) * phases p j) := by
      intro p
      have a : phases (F p) i = -phases p i := by
        unfold phases
        show ph (f p (i, false)) (f p (i, true)) = _
        simp only [f, if_true]
        cases p (i, false) <;> cases p (i, true) <;> simp [ph]
      have b : phases (F p) j = phases p j := by
        unfold phases
        show ph (f p (j, false)) (f p (j, true)) = _
        simp [f, Ne.symm h]
      rw [a, b, star_neg, neg_mul]
    have s := Equiv.sum_comp F fun p : Outs n => star (phases p i) * phases p j
    simp only [neg, Finset.sum_neg_distrib] at s
    have : (2 : ℂ) * ∑ p : Outs n, star (phases p i) * phases p j = 0 := by linear_combination -s
    simpa using this

theorem the_trace_is_all_preparations (X : Matrix (Fin n) (Fin n) ℂ) :
    ∑ p : Outs n, twoEnded (phases p) (phases p) X = 4 ^ n * X.trace.re := by
  have a : ∑ p : Outs n, star (phases p) ⬝ᵥ (X *ᵥ phases p) = 4 ^ n * X.trace := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
    rw [Finset.sum_comm]
    have : ∀ i, ∑ p : Outs n, ∑ j, star (phases p i) * (X i j * phases p j) = 4 ^ n * X i i := by
      intro i
      rw [Finset.sum_comm]
      have : ∀ j, ∑ p : Outs n, star (phases p i) * (X i j * phases p j) = X i j * if i = j then (4 : ℂ) ^ n else 0 := by
        intro j; rw [← all_preparations_come_to_the_unit, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
      simp only [this]; simp; ring
    simp only [this, Matrix.trace, Matrix.diag, Finset.mul_sum]
  have r : ∑ p : Outs n, twoEnded (phases p) (phases p) X = (∑ p : Outs n, star (phases p) ⬝ᵥ (X *ᵥ phases p)).re := by
    rw [Complex.re_sum]; rfl
  rw [r, a, show (4 : ℂ) ^ n = ((4 ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

include hT in
/-- **3. Paper 5's ledger sandwich is run.** Prepare through any family `B` of runs, ask the family `S`, reverse through
`B`, and close: each member is a closed run, from a preparation to its own test. Over all the single preparations as
starts, the completed scores come to the trace of `b* E b`, with `b` the number of `B` and `E` the effect of `S`. -/
theorem the_ledger_sandwich_is_run (B S : List (List (RMove n))) :
    (1 / 2 : ℝ) * (∑ p : Outs n, runScore eps T [p] (through (B.map rwalkBack) [[]] B) [p]) +
      (1 / (2 * S.length) : ℝ) * (∑ p : Outs n, runScore eps T [p] (through (B.map rwalkBack) S B) [p]) =
        eps * 4 ^ n * ((runNum B)ᴴ * effectOf S * runNum B).trace.re := by
  have k : ∀ S : List (List (RMove n)), ∑ p : Outs n, runScore eps T [p] (through (B.map rwalkBack) S B) [p] =
      eps * 4 ^ n * ((runNum B)ᴴ * runNum S * runNum B).trace.re := by
    intro S
    have : ∀ p : Outs n, runScore eps T [p] (through (B.map rwalkBack) S B) [p] =
        eps * twoEnded (phases p) (phases p) ((runNum B)ᴴ * runNum S * runNum B) := fun p => by
      rw [runScore_eq eps T hT, runNum_through, runNum_back]; simp [famNum]
    rw [Finset.sum_congr rfl fun p _ => this p, ← Finset.mul_sum, the_trace_is_all_preparations]; ring
  have adj : ((runNum B)ᴴ * (runNum S)ᴴ * runNum B).trace.re = ((runNum B)ᴴ * runNum S * runNum B).trace.re := by
    have : (runNum B)ᴴ * (runNum S)ᴴ * runNum B = ((runNum B)ᴴ * runNum S * runNum B)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [this, trace_conjTranspose]; simp
  rw [k, k, show runNum [[]] = (1 : Matrix (Fin n) (Fin n) ℂ) by simp [runNum, ract], effectOf]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, trace_add, trace_smul, Complex.add_re, Complex.smul_re,
    smul_eq_mul, adj]
  by_cases hS : (S.length : ℝ) = 0
  · simp [hS]; ring
  · field_simp; ring

include heps hT in
/-- **4. With one making and no way back, no fixed test reads an effect.** Let the test at the end be the test of one
fixed object `o`, whatever was prepared. A preparation and the same preparation turned right round are one state, yet this
test pays a share of the one and the rest of the bill of the other. So what it returns is no state's reading of any class. -/
theorem no_fixed_test_of_one_making_is_an_effect (hn : 1 ≤ n) (o : Outs n) (w : List (RMove n)) :
    (∀ p : Outs n, stateOf ⟨[fun i => !p i], a_single_preparation_is_not_nothing hn _⟩ =
      stateOf ⟨[p], a_single_preparation_is_not_nothing hn p⟩) ∧
    ¬∃ E : Matrix (Fin n) (Fin n) ℂ, ∀ p : Outs n,
      1 / 2 + runScore eps T [o] [w] [p] / (2 * (eps * n)) = stateOf ⟨[p], a_single_preparation_is_not_nothing hn p⟩ E := by
  have one : ∀ q : Outs n, famNum [q] = phases q := fun q => by simp [famNum]
  have same : ∀ p : Outs n, stateOf ⟨[fun i => !p i], a_single_preparation_is_not_nothing hn _⟩ =
      stateOf ⟨[p], a_single_preparation_is_not_nothing hn p⟩ := by
    intro p
    have t : ∀ X : Matrix (Fin n) (Fin n) ℂ, twoEnded (-phases p) (-phases p) X = twoEnded (phases p) (phases p) X := fun X => by
      simp [twoEnded, mulVec_neg]
    refine LinearMap.ext fun X => ?_
    simp only [stateOf, one, the_reverse_reads_minus, LinearMap.smul_apply, t]
  refine ⟨same, ?_⟩
  rintro ⟨E, hE⟩
  obtain ⟨p, hp⟩ : ∃ p, doneTo (holdsOf w) p = o := by
    obtain ⟨b, hb⟩ := every_reading_is_prepared_by_a_run o
    refine ⟨doneTo (holdsOf (rwalkBack w)) o, phases_tell_all ?_⟩
    rw [a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does, Matrix.mulVec_mulVec, ract_back,
      mul_eq_one_comm.mp (ract_unitary w), one_mulVec]
  have sc : ∀ q, runScore eps T [o] [w] [q] = eps * twoEnded (phases q) (phases o) (ract w) := fun q => by
    rw [runScore_eq eps T hT, one, one]; simp [runNum]
  have full : twoEnded (phases p) (phases o) (ract w) = n := by
    have h := the_score_counts_what_is_read_alike o o
    have a : alike o o = 2 * n := by simp [alike, Finset.card_univ, mul_comm]
    rw [a] at h
    have : twoEnded (phases p) (phases o) (ract w) = score (phases o) (phases o) := by
      rw [score_eq]
      simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← a_run_does_what_its_matrix_does, hp]; simp [dotProduct, Complex.re_sum]
    rw [this, h]; push_cast; ring
  have rev : twoEnded (phases fun i => !p i) (phases o) (ract w) = -n := by
    rw [the_reverse_reads_minus, ← full]; simp [twoEnded, mulVec_neg]
  have h1 := hE p
  have h2 := hE fun i => !p i
  rw [same p, ← h1, sc, sc, full, rev] at h2
  have nn : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp at h2
  linarith

theorem wide_acts (h : Hold n) (p q : Outs n) : (wide h).act (both p q) = both (h.act p) q := by
  funext x; obtain ⟨r, b⟩ := x
  refine Fin.addCases (fun i => ?_) (fun i => ?_) r <;> simp [Hold.act, mono, both, wide, -Fin.natAdd_eq_addNat]

theorem wide_run (l : List (Hold n)) (p q : Outs n) : doneTo (l.map wide) (both p q) = both (doneTo l p) q := by
  induction l generalizing p with
  | nil => rfl
  | cons h l ih => show doneTo (l.map wide) ((wide h).act (both p q)) = _; rw [wide_acts, ih]; rfl

theorem compareAt_reads (r : Fin n) (a b : Outs n) (o : Outs (n + n + 1)) (h : readAgainst o = both a b) :
    phases (readAgainst ((compareAt r).act o)) (Fin.castAdd n r) = -(phases a r * star (phases b r)) := by
  have ne : (Fin.castAdd n r).succ ≠ (Fin.natAdd n r).succ := by
    intro h; have := congrArg Fin.val h; have := r.2; simp [-Fin.natAdd_eq_addNat] at *; omega
  have s1 : (compareAt r).σ (Fin.castAdd n r).succ = (Fin.castAdd n r).succ :=
    Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) ne
  have s0 : (compareAt r).σ 0 = (Fin.natAdd n r).succ := Equiv.swap_apply_left _ _
  have b1 : (compareAt r).c (Fin.castAdd n r).succ = true := by simp [compareAt]
  have b0 : (compareAt r).c 0 = false := by simp [compareAt, (Fin.succ_ne_zero _).symm]
  have u : star (phases o 0) * phases o 0 = 1 := by
    unfold phases; cases o (0, false) <;> cases o (0, true) <;> simp [ph]
  have ra : phases a r = phases o (Fin.castAdd n r).succ * star (phases o 0) := by
    rw [← read_against, h]; simp [phases, both]
  have rb : phases b r = phases o (Fin.natAdd n r).succ * star (phases o 0) := by
    rw [← read_against, h]; simp [phases, both, -Fin.natAdd_eq_addNat]
  rw [read_against, unit_of_a_hold, unit_of_a_hold, s1, s0, b1, b0, ra, rb]
  simp only [compareAt, unitOf, star_mul', star_star, star_one]
  linear_combination (phases o (Fin.castAdd n r).succ * star (phases o (Fin.natAdd n r).succ)) * u

theorem markedAt_card (r : Fin n) (a b : Outs n) : ((markedAt r a b).card : ℝ) = 1 + (star (phases b r) * phases a r).re := by
  have h := compareAt_reads r a b (place (both a b)) (every_combination_is_held _)
  set v := readAgainst ((compareAt r).act (place (both a b))) with hv
  have c : (markedAt r a b) = (Finset.univ.filter fun x : Bool => v (Fin.castAdd n r, x) = true).map
      ⟨fun x => (Fin.castAdd n r, x), fun x y h => (Prod.ext_iff.1 h).2⟩ := by
    ext ⟨s, x⟩
    simp only [markedAt, marked, ← hv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨x, by rw [← h2]; exact h1, Prod.ext h2.symm rfl⟩
    · rintro ⟨y, h1, h2⟩
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
      exact ⟨by rw [← h2]; exact h1, h3.symm⟩
  have k : (((Finset.univ.filter fun x : Bool => v (Fin.castAdd n r, x) = true).card : ℕ) : ℝ) = 1 - (phases v (Fin.castAdd n r)).re := by
    rw [Finset.card_filter, Fintype.sum_bool]
    unfold phases
    cases h0 : v (Fin.castAdd n r, false) <;> cases h1 : v (Fin.castAdd n r, true) <;>
      norm_num [ph]
  rw [c, Finset.card_map, k, h, mul_comm]; simp; ring

theorem compareWord_draws (w : List (RMove n)) (r : Fin n) (S : Finset (Rd (n + n))) : drawn (compareWord w r S) = S := by
  rw [compareWord, after_draws]
  show drawn (drawAll S.toList) = S
  rw [drawn_drawAll, Finset.toList_toFinset]

include hC hT in
/-- **5. Two makings and one fixed comparison.** Hold two makings `p` and `q` together. Do the run on the first, and at each
ring compare the two and draw what then reads marked. No hold hangs on what was made. Each comparison is there, inside the
capacity, and draws only on its own ring. Together the `n` comparisons pay `n e`, and the score of `q` with `p` through
the run. -/
theorem two_makings_and_one_fixed_comparison (w : List (RMove n)) (p q : Outs n) (x : StM m (n + n)) (hx : x.2 = ∅)
    (hr : readAgainst (m.outs (n + n) x.1) = both p q) :
    (∀ r : Fin n, CtM m e C (n + n) x ⟨n + n, compareWord w r (markedAt r (doneTo (holdsOf w) p) q)⟩) ∧
      ∑ r : Fin n, (calibration e (n + n) (resource (n + n) ⟨n + n, compareWord w r (markedAt r (doneTo (holdsOf w) p) q)⟩) : ℝ) =
        e * n + runScore (e : ℝ) T [q] [w] [p] := by
  constructor
  · intro r
    set S := markedAt r (doneTo (holdsOf w) p) q with hS
    obtain ⟨z, h1, h2, h3⟩ := holds_run m ((holdsOf w).map wide) x hx
    rw [hr, wide_run] at h2
    obtain ⟨y, hy, _, _⟩ := drawings_run m S.toList (m.act _ (compareAt r) z.1, z.2) fun o ho => by
      have := (Finset.mem_filter.1 (Finset.mem_toList.1 ho)).1
      have t := (Finset.mem_filter.1 this).2
      rw [← t]
      show readAgainst (m.outs _ (m.act _ (compareAt r) z.1)) o = _
      rw [m.acts]
      exact congrFun (holds_read_alike _ _ _ (by rw [h2, every_combination_is_held])) o
    refine ⟨⟨y, h3 _ y ⟨_, ⟨rfl, fun o ho => ?_⟩, hy⟩⟩, ?_⟩
    · rw [h1] at ho; exact absurd ho (Finset.notMem_empty o)
    · rw [bill, compareWord_draws]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ bot_le) (hC (n + n))
      have : S.card ≤ 2 * (n + n) := (Finset.card_le_univ S).trans (by simp [mul_comm])
      exact_mod_cast this
  · have b : ∀ r : Fin n, (calibration e (n + n) (resource (n + n) ⟨n + n, compareWord w r (markedAt r (doneTo (holdsOf w) p) q)⟩) : ℝ) =
        e * (1 + (star (phases q r) * phases (doneTo (holdsOf w) p) r).re) := fun r => by
      rw [bill, compareWord_draws, ← markedAt_card]; push_cast; rfl
    rw [Finset.sum_congr rfl fun r _ => b r, ← Finset.mul_sum, Finset.sum_add_distrib, runScore_eq _ T hT]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [a_run_does_what_its_matrix_does]
    simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Pi.star_apply, Complex.re_sum]
    simp [famNum, runNum, mul_add]

include hT in
/-- **6. So the fixed comparison reads every effect at every state.** For one preparation made twice, the share it pays is
the state's reading of the run's effect. For a merged family made twice, each member of the one making with each of the
other, half and half of what it pays through the run over what it pays through nothing is the state's reading too. -/
theorem the_fixed_comparison_reads_every_effect (he : 0 < e) (hn : 1 ≤ n) (w : List (RMove n)) :
    (∀ p : Outs n, (∑ r : Fin n, (calibration e (n + n) (resource (n + n) ⟨n + n, compareWord w r (markedAt r (doneTo (holdsOf w) p) p)⟩) : ℝ)) /
        (2 * (e * n)) = stateOf ⟨[p], a_single_preparation_is_not_nothing hn p⟩ (effect w)) ∧
      ∀ P : Prep n, 1 / 2 + (P.1.map fun q => (P.1.map fun p => compared e w q p).sum).sum /
        (2 * (P.1.map fun q => (P.1.map fun p => compared e ([] : List (RMove n)) q p).sum).sum) = stateOf P (effect w) := by
  have en : (0 : ℝ) < e := by exact_mod_cast he
  have nn : (0 : ℝ) < n := by exact_mod_cast hn
  let m : Made := ⟨fun g => Outs (g + 1), fun _ x => x, fun _ h x => h.act x, fun _ _ _ => rfl, fun _ o => ⟨o, rfl⟩⟩
  have pay : ∀ (w : List (RMove n)) (p q : Outs n),
      ∑ r : Fin n, (calibration e (n + n) (resource (n + n) ⟨n + n, compareWord w r (markedAt r (doneTo (holdsOf w) p) q)⟩) : ℝ) =
        e * n + runScore (e : ℝ) T [q] [w] [p] := fun w p q =>
    (two_makings_and_one_fixed_comparison m e (fun g => e * (2 * g : ℕ)) (fun _ => le_rfl) T hT w p q (place (both p q), ∅) rfl
      (every_combination_is_held _)).2
  have fam : ∀ (w : List (RMove n)) (E P : List (Outs n)), (E.map fun q => (P.map fun p => compared e w q p).sum).sum = runScore (e : ℝ) T E [w] P := by
    intro w E P
    have c : ∀ q p, compared e w q p = e * twoEnded (phases p) (phases q) (ract w) := fun q p => by
      rw [compared, pay, runScore_eq _ T hT]; simp [famNum, runNum]
    have inner : ∀ q, (P.map fun p => compared e w q p).sum = e * twoEnded (famNum P) (phases q) (ract w) := by
      intro q
      induction P with
      | nil => simp [famNum, twoEnded_zero_in]
      | cons p P ih => rw [List.map_cons, List.sum_cons, ih, c, famNum_cons, twoEnded_add_in]; ring
    rw [runScore_eq _ T hT, show runNum [w] = ract w by simp [runNum]]
    simp only [inner]
    induction E with
    | nil => simp [famNum, twoEnded_zero_out]
    | cons q E ih => rw [List.map_cons, List.sum_cons, ih, famNum_cons, twoEnded_add_out]; ring
  refine ⟨fun p => ?_, fun P => ?_⟩
  · have r := (what_is_returned_is_the_states_reading (e : ℝ) en T hT ⟨[p], a_single_preparation_is_not_nothing hn p⟩ [w] (by simp)).1
    rw [effectOf_one] at r
    rw [← r, pay]
    have full : runScore (e : ℝ) T [p] [[]] [p] = e * n := by
      have h := the_score_counts_what_is_read_alike p p
      have a : alike p p = 2 * n := by simp [alike, Finset.card_univ, mul_comm]
      rw [a, score_eq] at h
      rw [runScore_eq _ T hT]
      have : twoEnded (famNum [p]) (famNum [p]) (runNum [[]]) = n := by
        simp only [famNum, runNum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ract, twoEnded, LinearMap.coe_mk,
          AddHom.coe_mk, one_mulVec, dotProduct, Complex.re_sum, Pi.star_apply]
        push_cast at h; linarith
      rw [this]
    unfold returned
    rw [full]
    simp only [List.length_cons, List.length_nil]
    field_simp; push_cast; ring
  · have r := (what_is_returned_is_the_states_reading (e : ℝ) en T hT P [w] (by simp)).1
    rw [effectOf_one] at r
    rw [← r, fam, fam, returned]
    simp

end APFSib.K2FixedClose
