/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-08; not gated, not reviewed)
name: APFOne_through_the_links_turned_over_every_hand_of_three_tables_is_reversed_so_under_the_checkerboard_hands_it_turns_over_one_cell_over_and_under_the_tube_form_it_does_not
title: Through any links turned over, every table a place reads is the conjugate of the table through the links, with its off-corners reversed, so the hand of every three tables is reversed. The side reading and one tick read ahead give the same two tables through every links, and the hand of a third against them is the real part of its off-corner. Under the checkerboard hands the tables one cell over are the tables here through the links turned over, so every hand turns over from cell to cell; three tables have hand minus two at the origin and two one cell over, and no unitary table carries the origin's tables to those one cell over. Under the tube form the tables one cell over are the tables here, and the same three have hand minus two at both
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 14:15 Pacific: "you are going to need to derive the
 answers you seek". NOTE pass 462, sections 2 to 4. Pass 245's mirror (runThrough_mirror), retyped here for the
 world's own run of row 492. Sib's 2026-11-28 file on patterns no word can see (her run_e1, run_e2 and the
 off-corner through the links turned over), whose steps are retyped here for every entry. Pass 248's moves.
 Sib's 253: the side reading and one tick then read are two sharp axes at a place.
status: PROVED as stated, each theorem on the hypotheses it names, about the SUPPLIED world's own run of row 492
 through the links named. Nothing is derived from the inputs.
statement: in words.
 1. The mirror. Through any links, a tick of a mirrored field is the mirror, one quarter turn back, of the tick
    through the links turned over; the common knock of a mirrored field is its mirror a half turn on. So a list
    of ticks and knocks, run on a mirrored field, is the mirror of the same list run through the links turned over.
 2. So, through any links and for any list of ticks and knocks, the row a place reads is a unit complex number
    times one and minus one times the conjugate of the row through the links turned over; and each table is the
    conjugate of the table through the links turned over, with its two off-corners reversed.
 3. So the hand of every three tables a place reads through the links turned over is the reverse of their hand
    through the links. Where every table is real off its corners this way, every hand is nought.
 4. A unitary table, taken on both sides of three tables, leaves their hand.
 5. Through every links, the side reading with the axis reads the table with one in its first corner and nought
    elsewhere; one tick along the first axis, read one step ahead with the axis, reads the table with one on its
    corners, i in the first off-corner and minus i in the second. Against these two, the hand of any third table
    is the real part of its first off-corner.
 6. A list of ticks and knocks reads at a place moved by a, from a place moved by a, what it reads through the
    links read from moved places.
 7. The checkerboard hands read from places one cell over are the checkerboard hands turned over. The tube form
    read from places one cell over is the tube form.
 8. So under the checkerboard hands, every table one cell over is the conjugate of the table here with its
    off-corners reversed, and every hand of three tables one cell over is the reverse of their hand here. Under
    the tube form every table one cell over is the table here.
 9. Four ticks, along the second, first, second and first axes, read back at the origin against the axis, have
    the same row at the origin under both: minus one plus i, and one minus i. With the side reading and one tick,
    their hand at the origin is minus two under both.
 10. So under the checkerboard hands their hand one cell over is two, and no unitary table, taken on both sides,
     carries every table the origin reads to the table one cell over read at the place moved alike. Under the
     tube form it is minus two one cell over, and the table one, taken on both sides, carries every table.
note: What this is not. It does not state K4's clause 27 for the bridge's joints under general links, and it does
 not show that every identification of two places' tables that keeps their products and adjoints is a unitary
 one or a unitary one with the conjugate; the step from statement 10 to clause 27 is by hand (NOTE pass 462 and
 the NOTE of this pass). The tables carry no scale for the ticks. Nothing here says a weight is a probability.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheHandOfThreeTablesAPlaceReadsAPlaceMovedLinksTurnedOverAndReadFromMovedPlacesAFieldsMirrorTheCheckerboardHandsAndTheTubeForm
import Theorems.Thm_APFOne_Sibs_hand_through_any_links_every_one_of_the_worlds_own_steps_goes_with_the_common_knock_so_a_ways_carrying_goes_with_the_knock_and_not_its_reverse_and_adds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.AWaysCarrying APFOne.SibsCarryingByComplexMultiples

namespace APFOne.TheHandOfAPlace

/-! ### 1. The mirror -/

theorem iPow_lit : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by
  decide

theorem conjN_iPow (m : ZMod 4) (q : Num4) : conjN (iPow m q) = iPow (-m) (conjN q) := by
  rcases iPow_lit m with rfl | rfl | rfl | rfl
  · rfl
  · show conjN (iTurn q) = iTurn (iTurn (iTurn (conjN q)))
    simp only [iTurn_apply, conjN, neg_neg]
  · show conjN (iTurn (iTurn q)) = iTurn (iTurn (conjN q))
    simp only [iTurn_apply, conjN]
  · show conjN (iTurn (iTurn (iTurn q))) = iTurn (conjN q)
    simp only [iTurn_apply, conjN, neg_neg]

theorem mirN_trueFrom (a b : Num4) : mirN (trueFrom a b) = trueFrom (conjN a) (iPow 2 (conjN b)) := by
  rw [two_quarter_turns_are_the_sign]
  simp only [mirN, trueFrom, conjN, neg_neg]

theorem relay_mirN (q : Num4) : APFPaper6.MarkWorld.relay (mirN q) = conjN (APFPaper6.MarkWorld.relay q) := by
  simp only [APFPaper6.MarkWorld.relay, mirN, conjN]
  ext <;> simp <;> ring

theorem mirN_iTurn (q : Num4) : mirN (iTurn q) = iPow 3 (mirN q) := by
  show mirN (iTurn q) = iTurn (iTurn (iTurn (mirN q)))
  simp only [iTurn_apply, mirN, neg_neg]

theorem mirN_zero : mirN ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp [mirN]

theorem par_behind (k : Fin 3) (p : V3) : par (behind k p) = par p - 1 := by
  fin_cases k <;> simp [par, behind] <;> ring

theorem par_ahead (k : Fin 3) (p : V3) : par (ahead k p) = par p + 1 := by
  fin_cases k <;> simp [par, ahead] <;> ring

theorem tick_mirF (k : Fin 3) (lnk : V3 → ZMod 4) (n : ZMod 4) (ψ : V3 → Num4) :
    tickThrough k lnk (mirF n ψ) = mirF (n - 1) (tickThrough k (fun q => -lnk q) ψ) := by
  funext p
  simp only [tickThrough, mirF, par_behind, par_ahead, relay_iPow, relay_mirN]
  rw [mirN_trueFrom, conjN_iPow, conjN_iPow, neg_neg, neg_neg, ← iPow_add, ← iPow_add, ← iPow_add,
    iPow_trueFrom, ← iPow_add, ← iPow_add]
  congr 2 <;> ring

theorem knock_mirF (n : ZMod 4) (ψ : V3 → Num4) :
    (fun p => iTurn (mirF n ψ p)) = mirF (n + 2) (fun p => iTurn (ψ p)) := by
  funext p
  simp only [mirF, mirN_iTurn]
  rw [← iPow_add]
  show iPow 1 (iPow _ _) = _
  rw [← iPow_add]
  congr 1
  ring_nf
  rw [show (5 : ZMod 4) = 1 from rfl]

theorem moveless_tail (st : WorldStep) (l : List WorldStep) (h : Moveless (st :: l)) : Moveless l :=
  fun st' hst' => h st' (List.mem_cons_of_mem st hst')

theorem run_mirF (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (hl : Moveless l) :
    ∀ (n : ZMod 4) (ψ : V3 → Num4), runW L l (mirF n ψ) = mirF (n + shiftOf l) (runW (negL L) l ψ) := by
  induction l with
  | nil => intro n ψ; simp [runW, shiftOf]
  | cons st l ih =>
    intro n ψ
    have ht := ih (moveless_tail st l hl)
    rcases hl st (List.mem_cons_self) with h | ⟨k, h⟩
    · subst h
      simp only [runW, shiftOf]
      rw [knock_mirF, ht]
      congr 1
      ring
    · subst h
      simp only [runW, shiftOf]
      rw [tick_mirF, ht]
      congr 1
      ring

/-! ### 2. A place's rows and tables through the links turned over -/

theorem partC_iTurn (s : Bool) (q : Num4) : partC s (iTurn q) = Complex.I * partC s q := by
  rw [iTurn_apply]
  cases s <;> apply Complex.ext <;> simp [partC, toC]

theorem partC_iterate (s : Bool) (m : ℕ) (q : Num4) : partC s (iTurn^[m] q) = Complex.I ^ m * partC s q := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', partC_iTurn, ih, pow_succ]; ring

theorem partC_iPow (s : Bool) (n : ZMod 4) (q : Num4) : partC s (iPow n q) = Complex.I ^ n.val * partC s q :=
  partC_iterate s n.val q

theorem partC_mirN_true (q : Num4) : partC true (mirN q) = star (partC true q) := by
  apply Complex.ext <;> simp [partC, toC, mirN]

theorem partC_mirN_false (q : Num4) : partC false (mirN q) = -star (partC false q) := by
  apply Complex.ext <;> simp [partC, toC, mirN]

theorem star_I_pow_mul (m : ℕ) : star (Complex.I ^ m) * Complex.I ^ m = 1 := by
  rw [star_pow, ← mul_pow, Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_pow]

theorem iPow_onlyAt (c : ZMod 4) (p : V3) (v : Num4) :
    onlyAt p (iPow c v) = fun x => iPow c (onlyAt p v x) := by
  funext x
  simp only [onlyAt]
  split_ifs
  · rfl
  · exact (iPow_zero_num c).symm

theorem run_iterate (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (m : ℕ) (ψ : V3 → Num4) :
    runW L l (fun x => iTurn^[m] (ψ x)) = fun x => iTurn^[m] (runW L l ψ x) := by
  induction m generalizing ψ with
  | zero => rfl
  | succ m ih =>
    have e : (fun x => iTurn^[m + 1] (ψ x)) = fun x => iTurn (iTurn^[m] (ψ x)) := by
      funext x; rw [Function.iterate_succ_apply']
    rw [e, every_run_goes_with_the_common_knock, ih]
    funext x
    rw [Function.iterate_succ_apply']

theorem run_iPow (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (c : ZMod 4) (ψ : V3 → Num4) :
    runW L l (fun x => iPow c (ψ x)) = fun x => iPow c (runW L l ψ x) :=
  run_iterate L l c.val ψ

theorem mirF_onlyAt (n : ZMod 4) (p : V3) (v : Num4) :
    mirF n (onlyAt p v) = onlyAt p (iPow (n + par p) (mirN v)) := by
  funext x
  by_cases h : x = p
  · subst h; simp [mirF, onlyAt]
  · simp [mirF, onlyAt, h, mirN_zero, iPow_zero_num]

/-- One side's sign: one with the axis, minus one against it. -/
theorem partC_mirN (s : Bool) (q : Num4) : partC s (mirN q) = (if s then 1 else -1) * star (partC s q) := by
  cases s
  · rw [partC_mirN_false]; simp
  · rw [partC_mirN_true]; simp

theorem readRow_negL (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (hl : Moveless l) (p q : V3) (s : Bool) :
    ∃ ε : ℂ, star ε * ε = 1 ∧
      ∀ j, readRow L l p q s j = ε * sg j * star (readRow (negL L) l p q s j) := by
  set m : ZMod 4 := -par p + shiftOf l
  set c : ℕ := (m + par q).val
  set σ : ℂ := if s then 1 else -1
  have hσ : star σ * σ = 1 := by
    simp only [σ]; split_ifs <;> simp
  have h1 : runW L l (onlyAt p ⟨1, 0, 0, 0⟩) = mirF m (runW (negL L) l (onlyAt p ⟨1, 0, 0, 0⟩)) := by
    rw [← run_mirF L l hl, mirF_onlyAt, neg_add_cancel, iPow_zero]
    congr 2
  have h2 : (fun x => iPow 2 (runW L l (onlyAt p ⟨0, 0, 1, 0⟩) x)) =
      mirF m (runW (negL L) l (onlyAt p ⟨0, 0, 1, 0⟩)) := by
    rw [← run_mirF L l hl, mirF_onlyAt, neg_add_cancel, iPow_zero, ← run_iPow, ← iPow_onlyAt]
    congr 2
  have A : partC s (runW L l (onlyAt p ⟨1, 0, 0, 0⟩) q) =
      Complex.I ^ c * σ * 1 * star (partC s (runW (negL L) l (onlyAt p ⟨1, 0, 0, 0⟩) q)) := by
    rw [h1]
    simp only [mirF]
    rw [partC_iPow, partC_mirN]
    ring
  have B : partC s (runW L l (onlyAt p ⟨0, 0, 1, 0⟩) q) =
      Complex.I ^ c * σ * (-1) * star (partC s (runW (negL L) l (onlyAt p ⟨0, 0, 1, 0⟩) q)) := by
    have e2 := congrFun h2 q
    simp only [mirF] at e2
    have e3 := congrArg (partC s) e2
    have h2v : ((2 : ZMod 4).val) = 2 := rfl
    rw [partC_iPow, partC_iPow, partC_mirN, h2v, Complex.I_sq] at e3
    linear_combination -e3
  refine ⟨Complex.I ^ c * σ, ?_, ?_⟩
  · rw [star_mul', mul_mul_mul_comm, star_I_pow_mul, hσ, one_mul]
  · intro j
    fin_cases j
    · exact A
    · exact B

theorem table_alg (ε a b si sj : ℂ) (hε : star ε * ε = 1) (hsi : star si = si) :
    star (ε * si * star a) * (ε * sj * star b) = si * sj * star (star a * b) := by
  rw [star_mul', star_mul', star_star, hsi, star_mul', star_star]
  linear_combination (si * sj * a * star b) * hε

theorem star_sg (i : Fin 2) : star (sg i) = sg i := by
  fin_cases i <;> simp [sg]

theorem table_negL (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (hl : Moveless l) (p q : V3) (s : Bool)
    (i j : Fin 2) : table L l p q s i j = sg i * sg j * star (table (negL L) l p q s i j) := by
  obtain ⟨ε, hε, hr⟩ := readRow_negL L l hl p q s
  simp only [table]
  rw [hr i, hr j, table_alg ε _ _ _ _ hε (star_sg i)]

theorem negL_negL (L : Fin 3 → V3 → ZMod 4) : negL (negL L) = L := by
  funext k q; simp [negL]

/-! ### 3. The hand -/

theorem trace_turned (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (Matrix.of (fun i j => sg i * sg j * star (A i j)) * Matrix.of (fun i j => sg i * sg j * star (B i j)) *
      Matrix.of (fun i j => sg i * sg j * star (C i j))) = star (Matrix.trace (A * B * C)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, sg,
    Matrix.cons_val_zero, Matrix.cons_val_one, star_add, star_mul']
  ring

theorem hand_turned (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    hand (Matrix.of (fun i j => sg i * sg j * star (A i j))) (Matrix.of (fun i j => sg i * sg j * star (B i j)))
      (Matrix.of (fun i j => sg i * sg j * star (C i j))) = -hand A B C := by
  simp only [hand]
  rw [trace_turned, Complex.star_def, Complex.conj_im]

theorem through_the_links_turned_over_every_hand_of_three_tables_is_reversed (L : Fin 3 → V3 → ZMod 4)
    (l1 l2 l3 : List WorldStep) (h1 : Moveless l1) (h2 : Moveless l2) (h3 : Moveless l3) (p q1 q2 q3 : V3)
    (s1 s2 s3 : Bool) :
    hand (table (negL L) l1 p q1 s1) (table (negL L) l2 p q2 s2) (table (negL L) l3 p q3 s3) =
      -hand (table L l1 p q1 s1) (table L l2 p q2 s2) (table L l3 p q3 s3) := by
  have e : ∀ (l : List WorldStep), Moveless l → ∀ q s,
      table (negL L) l p q s = Matrix.of (fun i j => sg i * sg j * star (table L l p q s i j)) := by
    intro l hl q s
    funext i j
    have h := table_negL (negL L) l hl p q s i j
    rw [negL_negL] at h
    rw [h, Matrix.of_apply]
  rw [e l1 h1, e l2 h2, e l3 h3, hand_turned]

theorem a_unitary_table_on_both_sides_leaves_the_hand (W A B C : Matrix (Fin 2) (Fin 2) ℂ)
    (hW : star W * W = 1) : hand (W * A * star W) (W * B * star W) (W * C * star W) = hand A B C := by
  simp only [hand]
  have e : W * A * star W * (W * B * star W) * (W * C * star W) = W * (A * B * C) * star W := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star W) W, hW, Matrix.one_mul, ← Matrix.mul_assoc (star W) W, hW, Matrix.one_mul]
  rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul]

/-! ### 4. Two tables the same through every links, and the hand of a third against them -/

theorem behind_ahead (k : Fin 3) (p : V3) : behind k (ahead k p) = p := by
  fin_cases k <;> simp [behind, ahead]

theorem ahead_ahead_ne (k : Fin 3) (p : V3) : ahead k (ahead k p) ≠ p := by
  fin_cases k <;> intro h <;> simp [ahead, V3.ext_iff] at h <;> omega

theorem partC_true_trueFrom (a b : Num4) : partC true (trueFrom a b) = partC true a := by
  simp [partC, toC, trueFrom]

theorem the_side_reading_reads_the_first_corner (L : Fin 3 → V3 → ZMod 4) (p : V3) (i j : Fin 2) :
    table L [] p p true i j = !![(1 : ℂ), 0; 0, 0] i j := by
  fin_cases i <;> fin_cases j <;> simp [table, readRow, runW, onlyAt, partC, toC]

theorem one_tick_read_ahead_reads_i_off_the_corners (L : Fin 3 → V3 → ZMod 4) (p : V3) (i j : Fin 2) :
    table L [.tick 0] p (ahead 0 p) true i j = !![(1 : ℂ), Complex.I; -Complex.I, 1] i j := by
  have e : ∀ v : Num4, runW L [.tick 0] (onlyAt p v) (ahead 0 p) =
      trueFrom (iPow (L 0 p) (APFPaper6.MarkWorld.relay v))
        (iPow (-(L 0 (ahead 0 p))) (APFPaper6.MarkWorld.relay ⟨0, 0, 0, 0⟩)) := by
    intro v
    simp only [runW, tickThrough, behind_ahead, onlyAt, if_true, ahead_ahead_ne, if_false]
  have h1 : partC true (runW L [.tick 0] (onlyAt p ⟨1, 0, 0, 0⟩) (ahead 0 p)) = Complex.I ^ (L 0 p).val := by
    rw [e, partC_true_trueFrom, partC_iPow]
    simp [partC, toC, APFPaper6.MarkWorld.relay]
  have h2 : partC true (runW L [.tick 0] (onlyAt p ⟨0, 0, 1, 0⟩) (ahead 0 p)) =
      Complex.I ^ (L 0 p).val * Complex.I := by
    rw [e, partC_true_trueFrom, partC_iPow]
    simp [partC, toC, APFPaper6.MarkWorld.relay]
  obtain ⟨u, hu_def⟩ : ∃ u : ℂ, u = Complex.I ^ (L 0 p).val := ⟨_, rfl⟩
  have hu : star u * u = 1 := by rw [hu_def]; exact star_I_pow_mul (L 0 p).val
  rw [← hu_def] at h1 h2
  have r0 : readRow L [.tick 0] p (ahead 0 p) true 0 = u := h1
  have r1 : readRow L [.tick 0] p (ahead 0 p) true 1 = u * Complex.I := h2
  have hI : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
  fin_cases i <;> fin_cases j
  · show star (readRow L [.tick 0] p (ahead 0 p) true 0) * readRow L [.tick 0] p (ahead 0 p) true 0 = 1
    rw [r0]; exact hu
  · show star (readRow L [.tick 0] p (ahead 0 p) true 0) * readRow L [.tick 0] p (ahead 0 p) true 1 = Complex.I
    rw [r0, r1]; linear_combination Complex.I * hu
  · show star (readRow L [.tick 0] p (ahead 0 p) true 1) * readRow L [.tick 0] p (ahead 0 p) true 0 = -Complex.I
    rw [r0, r1, star_mul', hI]; linear_combination -Complex.I * hu
  · show star (readRow L [.tick 0] p (ahead 0 p) true 1) * readRow L [.tick 0] p (ahead 0 p) true 1 = 1
    rw [r1, star_mul', hI]; linear_combination (-Complex.I * Complex.I) * hu - Complex.I_sq

theorem every_table_is_its_own_adjoint (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (p q : V3) (s : Bool) :
    table L l p q s 1 0 = star (table L l p q s 0 1) ∧ (table L l p q s 0 0).im = 0 := by
  constructor
  · simp only [table, star_mul', star_star]; ring
  · simp only [table, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

theorem against_the_two_the_hand_of_a_table_is_the_real_part_of_its_off_corner (L : Fin 3 → V3 → ZMod 4)
    (p : V3) (E : Matrix (Fin 2) (Fin 2) ℂ) (h10 : E 1 0 = star (E 0 1)) (h00 : (E 0 0).im = 0) :
    hand (table L [] p p true) (table L [.tick 0] p (ahead 0 p) true) E = (E 0 1).re := by
  have hZ : table L [] p p true = !![(1 : ℂ), 0; 0, 0] := by
    funext i j; exact the_side_reading_reads_the_first_corner L p i j
  have hY : table L [.tick 0] p (ahead 0 p) true = !![(1 : ℂ), Complex.I; -Complex.I, 1] := by
    funext i j; exact one_tick_read_ahead_reads_i_off_the_corners L p i j
  rw [hZ, hY]
  simp only [hand, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val',
    Matrix.cons_val_fin_one, h10]
  simp [Complex.star_def, h00]

/-! ### 5. A place moved -/

theorem behind_shift (k : Fin 3) (x a : V3) : behind k (shiftV x a) = shiftV (behind k x) a := by
  fin_cases k <;> simp [behind, shiftV] <;> ring

theorem ahead_shift (k : Fin 3) (x a : V3) : ahead k (shiftV x a) = shiftV (ahead k x) a := by
  fin_cases k <;> simp [ahead, shiftV] <;> ring

theorem tick_shift (k : Fin 3) (L : Fin 3 → V3 → ZMod 4) (a : V3) (ψ : V3 → Num4) (x : V3) :
    tickThrough k (L k) ψ (shiftV x a) = tickThrough k (pullL a L k) (fun y => ψ (shiftV y a)) x := by
  simp only [tickThrough, pullL, behind_shift, ahead_shift]

theorem run_shift (L : Fin 3 → V3 → ZMod 4) (a : V3) (l : List WorldStep) (hl : Moveless l) :
    ∀ ψ : V3 → Num4, (fun x => runW L l ψ (shiftV x a)) = runW (pullL a L) l (fun x => ψ (shiftV x a)) := by
  induction l with
  | nil => intro ψ; rfl
  | cons st l ih =>
    intro ψ
    have ht := ih (moveless_tail st l hl)
    rcases hl st (List.mem_cons_self) with h | ⟨k, h⟩
    · subst h
      simp only [runW]
      rw [ht]
    · subst h
      simp only [runW]
      rw [ht]
      congr 1
      funext x
      exact tick_shift k L a ψ x

theorem shiftV_inj (x p a : V3) (h : shiftV x a = shiftV p a) : x = p := by
  simp only [shiftV, V3.mk.injEq] at h
  ext <;> omega

theorem onlyAt_shift (p a : V3) (v : Num4) : (fun x => onlyAt (shiftV p a) v (shiftV x a)) = onlyAt p v := by
  funext x
  by_cases h : x = p
  · subst h; simp [onlyAt]
  · have h' : shiftV x a ≠ shiftV p a := fun e => h (shiftV_inj x p a e)
    simp [onlyAt, h, h']

theorem a_place_moved_reads_what_the_links_read_from_moved_places_read (L : Fin 3 → V3 → ZMod 4)
    (l : List WorldStep) (hl : Moveless l) (a p q : V3) (s : Bool) :
    table L l (shiftV p a) (shiftV q a) s = table (pullL a L) l p q s := by
  have key : ∀ v : Num4, runW L l (onlyAt (shiftV p a) v) (shiftV q a) = runW (pullL a L) l (onlyAt p v) q := by
    intro v
    have h : runW L l (onlyAt (shiftV p a) v) (shiftV q a) =
        runW (pullL a L) l (fun x => onlyAt (shiftV p a) v (shiftV x a)) q :=
      congrFun (run_shift L a l hl (onlyAt (shiftV p a) v)) q
    rw [h, onlyAt_shift]
  funext i j
  simp only [table, readRow, key]

/-! ### 6. The checkerboard hands and the tube form, one cell over -/

theorem the_checkerboard_hands_read_one_cell_over_are_the_checkerboard_hands_turned_over :
    pullL cellY cbLinks = negL cbLinks := by
  funext k q
  simp only [pullL, negL, cbLinks, shiftV, cellY, add_zero]
  by_cases hk : k = 1
  · simp only [hk, if_true]
    have hy : q.y % 4 = 0 ∨ q.y % 4 = 1 ∨ q.y % 4 = 2 ∨ q.y % 4 = 3 := by omega
    rcases hy with h | h | h | h
    · have h' : (q.y + 2) % 4 = 2 := by omega
      simp [h, h']
    · have h' : (q.y + 2) % 4 = 3 := by omega
      simp [h, h']
    · have h' : (q.y + 2) % 4 = 0 := by omega
      simp [h, h']
    · have h' : (q.y + 2) % 4 = 1 := by omega
      simp [h, h']
  · simp [hk]

theorem the_tube_form_read_one_cell_over_is_the_tube_form : pullL cellY tubeLinks = tubeLinks := by
  funext k q
  simp only [pullL, tubeLinks, shiftV, cellY, add_zero]
  by_cases h : q.y % 2 = 0
  · have h' : (q.y + 2) % 2 = 0 := by omega
    simp [h, h']
  · simp [h]

theorem under_the_checkerboard_hands_every_table_one_cell_over_is_the_conjugate_with_its_off_corners_reversed
    (l : List WorldStep) (hl : Moveless l) (p q : V3) (s : Bool) :
    table cbLinks l (shiftV p cellY) (shiftV q cellY) s =
      Matrix.of (fun i j => sg i * sg j * star (table cbLinks l p q s i j)) := by
  funext i j
  rw [a_place_moved_reads_what_the_links_read_from_moved_places_read cbLinks l hl,
    the_checkerboard_hands_read_one_cell_over_are_the_checkerboard_hands_turned_over,
    table_negL (negL cbLinks) l hl, negL_negL, Matrix.of_apply]

theorem under_the_checkerboard_hands_every_hand_of_three_tables_turns_over_one_cell_over
    (l1 l2 l3 : List WorldStep) (h1 : Moveless l1) (h2 : Moveless l2) (h3 : Moveless l3) (p q1 q2 q3 : V3)
    (s1 s2 s3 : Bool) :
    hand (table cbLinks l1 (shiftV p cellY) (shiftV q1 cellY) s1) (table cbLinks l2 (shiftV p cellY) (shiftV q2 cellY) s2)
      (table cbLinks l3 (shiftV p cellY) (shiftV q3 cellY) s3) =
      -hand (table cbLinks l1 p q1 s1) (table cbLinks l2 p q2 s2) (table cbLinks l3 p q3 s3) := by
  rw [under_the_checkerboard_hands_every_table_one_cell_over_is_the_conjugate_with_its_off_corners_reversed l1 h1,
    under_the_checkerboard_hands_every_table_one_cell_over_is_the_conjugate_with_its_off_corners_reversed l2 h2,
    under_the_checkerboard_hands_every_table_one_cell_over_is_the_conjugate_with_its_off_corners_reversed l3 h3,
    hand_turned]

theorem under_the_tube_form_every_table_one_cell_over_is_the_table_here (l : List WorldStep) (hl : Moveless l)
    (p q : V3) (s : Bool) : table tubeLinks l (shiftV p cellY) (shiftV q cellY) s = table tubeLinks l p q s := by
  rw [a_place_moved_reads_what_the_links_read_from_moved_places_read tubeLinks l hl,
    the_tube_form_read_one_cell_over_is_the_tube_form]

/-! ### 7. Three tables at the origin, and one cell over -/

theorem moveless_ticks (ks : List (Fin 3)) : Moveless (ks.map WorldStep.tick) := by
  intro st hst
  rw [List.mem_map] at hst
  obtain ⟨k, _, rfl⟩ := hst
  exact Or.inr ⟨k, rfl⟩

theorem moveless_nil : Moveless [] := moveless_ticks []

theorem moveless_one_tick : Moveless [.tick 0] := moveless_ticks [0]

theorem moveless_four_ticks : Moveless [.tick 1, .tick 0, .tick 1, .tick 0] := moveless_ticks [1, 0, 1, 0]

theorem under_the_checkerboard_hands_four_ticks_carry_the_part_with_the_axis_to :
    runW cbLinks [.tick 1, .tick 0, .tick 1, .tick 0] (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩) ⟨0, 0, 0⟩ = ⟨2, 0, -1, 1⟩ := by
  decide

theorem under_the_checkerboard_hands_four_ticks_carry_the_part_against_the_axis_to :
    runW cbLinks [.tick 1, .tick 0, .tick 1, .tick 0] (onlyAt ⟨0, 0, 0⟩ ⟨0, 0, 1, 0⟩) ⟨0, 0, 0⟩ = ⟨0, 0, 1, -1⟩ := by
  decide

theorem under_the_tube_form_four_ticks_carry_the_part_with_the_axis_to :
    runW tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩) ⟨0, 0, 0⟩ = ⟨2, 0, -1, 1⟩ := by
  decide

theorem under_the_tube_form_four_ticks_carry_the_part_against_the_axis_to :
    runW tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] (onlyAt ⟨0, 0, 0⟩ ⟨0, 0, 1, 0⟩) ⟨0, 0, 0⟩ = ⟨0, 0, 1, -1⟩ := by
  decide

theorem four_ticks_read_back_against_the_axis_have_off_corner_minus_two (L : Fin 3 → V3 → ZMod 4)
    (h1 : runW L [.tick 1, .tick 0, .tick 1, .tick 0] (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩) ⟨0, 0, 0⟩ = ⟨2, 0, -1, 1⟩)
    (h2 : runW L [.tick 1, .tick 0, .tick 1, .tick 0] (onlyAt ⟨0, 0, 0⟩ ⟨0, 0, 1, 0⟩) ⟨0, 0, 0⟩ = ⟨0, 0, 1, -1⟩) :
    table L [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false 0 1 = -2 := by
  show star (partC false (runW L [.tick 1, .tick 0, .tick 1, .tick 0] (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩) ⟨0, 0, 0⟩)) *
    partC false (runW L [.tick 1, .tick 0, .tick 1, .tick 0] (onlyAt ⟨0, 0, 0⟩ ⟨0, 0, 1, 0⟩) ⟨0, 0, 0⟩) = -2
  rw [h1, h2]
  apply Complex.ext <;> simp [partC, toC] <;> norm_num

theorem the_hand_of_the_three_at_the_origin_is_minus_two (L : Fin 3 → V3 → ZMod 4)
    (h1 : runW L [.tick 1, .tick 0, .tick 1, .tick 0] (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩) ⟨0, 0, 0⟩ = ⟨2, 0, -1, 1⟩)
    (h2 : runW L [.tick 1, .tick 0, .tick 1, .tick 0] (onlyAt ⟨0, 0, 0⟩ ⟨0, 0, 1, 0⟩) ⟨0, 0, 0⟩ = ⟨0, 0, 1, -1⟩) :
    hand (table L [] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true) (table L [.tick 0] ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) true)
      (table L [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false) = -2 := by
  obtain ⟨h10, h00⟩ := every_table_is_its_own_adjoint L [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false
  rw [against_the_two_the_hand_of_a_table_is_the_real_part_of_its_off_corner L _ _ h10 h00,
    four_ticks_read_back_against_the_axis_have_off_corner_minus_two L h1 h2]
  simp

theorem under_the_checkerboard_hands_the_three_have_hand_minus_two_at_the_origin :
    hand (table cbLinks [] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true) (table cbLinks [.tick 0] ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) true)
      (table cbLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false) = -2 :=
  the_hand_of_the_three_at_the_origin_is_minus_two cbLinks
    under_the_checkerboard_hands_four_ticks_carry_the_part_with_the_axis_to
    under_the_checkerboard_hands_four_ticks_carry_the_part_against_the_axis_to

theorem under_the_checkerboard_hands_the_three_have_hand_two_one_cell_over :
    hand (table cbLinks [] (shiftV ⟨0, 0, 0⟩ cellY) (shiftV ⟨0, 0, 0⟩ cellY) true)
      (table cbLinks [.tick 0] (shiftV ⟨0, 0, 0⟩ cellY) (shiftV (ahead 0 ⟨0, 0, 0⟩) cellY) true)
      (table cbLinks [.tick 1, .tick 0, .tick 1, .tick 0] (shiftV ⟨0, 0, 0⟩ cellY) (shiftV ⟨0, 0, 0⟩ cellY) false) = 2 := by
  rw [under_the_checkerboard_hands_every_hand_of_three_tables_turns_over_one_cell_over _ _ _ moveless_nil
    moveless_one_tick moveless_four_ticks, under_the_checkerboard_hands_the_three_have_hand_minus_two_at_the_origin]
  norm_num

theorem under_the_checkerboard_hands_no_unitary_table_carries_the_tables_at_the_origin_to_the_tables_one_cell_over :
    ¬ ∃ W : Matrix (Fin 2) (Fin 2) ℂ, star W * W = 1 ∧ ∀ (l : List WorldStep), Moveless l → ∀ (q : V3) (s : Bool),
      table cbLinks l (shiftV ⟨0, 0, 0⟩ cellY) (shiftV q cellY) s = W * table cbLinks l ⟨0, 0, 0⟩ q s * star W := by
  rintro ⟨W, hW, hT⟩
  have h := under_the_checkerboard_hands_the_three_have_hand_two_one_cell_over
  rw [hT [] moveless_nil, hT [.tick 0] moveless_one_tick, hT _ moveless_four_ticks,
    a_unitary_table_on_both_sides_leaves_the_hand _ _ _ _ hW,
    under_the_checkerboard_hands_the_three_have_hand_minus_two_at_the_origin] at h
  norm_num at h

theorem under_the_tube_form_the_three_have_hand_minus_two_at_the_origin_and_one_cell_over :
    hand (table tubeLinks [] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true) (table tubeLinks [.tick 0] ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) true)
      (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false) = -2 ∧
    hand (table tubeLinks [] (shiftV ⟨0, 0, 0⟩ cellY) (shiftV ⟨0, 0, 0⟩ cellY) true)
      (table tubeLinks [.tick 0] (shiftV ⟨0, 0, 0⟩ cellY) (shiftV (ahead 0 ⟨0, 0, 0⟩) cellY) true)
      (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] (shiftV ⟨0, 0, 0⟩ cellY) (shiftV ⟨0, 0, 0⟩ cellY) false) = -2 := by
  have h0 := the_hand_of_the_three_at_the_origin_is_minus_two tubeLinks
    under_the_tube_form_four_ticks_carry_the_part_with_the_axis_to
    under_the_tube_form_four_ticks_carry_the_part_against_the_axis_to
  refine ⟨h0, ?_⟩
  rw [under_the_tube_form_every_table_one_cell_over_is_the_table_here _ moveless_nil,
    under_the_tube_form_every_table_one_cell_over_is_the_table_here _ moveless_one_tick,
    under_the_tube_form_every_table_one_cell_over_is_the_table_here _ moveless_four_ticks]
  exact h0

theorem under_the_tube_form_the_table_one_carries_every_table_at_a_place_to_the_table_one_cell_over (p : V3) :
    ∃ W : Matrix (Fin 2) (Fin 2) ℂ, star W * W = 1 ∧ ∀ (l : List WorldStep), Moveless l → ∀ (q : V3) (s : Bool),
      table tubeLinks l (shiftV p cellY) (shiftV q cellY) s = W * table tubeLinks l p q s * star W := by
  refine ⟨1, by simp, ?_⟩
  intro l hl q s
  rw [under_the_tube_form_every_table_one_cell_over_is_the_table_here l hl, star_one, Matrix.one_mul, Matrix.mul_one]

end APFOne.TheHandOfAPlace
