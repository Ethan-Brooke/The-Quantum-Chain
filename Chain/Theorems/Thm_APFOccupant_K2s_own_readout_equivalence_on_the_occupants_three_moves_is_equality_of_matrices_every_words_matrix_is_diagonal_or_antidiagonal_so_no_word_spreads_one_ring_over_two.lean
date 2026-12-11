/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_K2s_own_readout_equivalence_on_the_occupants_three_moves_is_equality_of_matrices_every_words_matrix_is_diagonal_or_antidiagonal_so_no_word_spreads_one_ring_over_two
title: K2's own readout equivalence on the occupant's three moves is equality of matrices; every word's matrix is
 diagonal or antidiagonal, so no word spreads one ring over two
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-09 18:39 Pacific: "proceed" (Sib's side passes 13 and 14,
 next at this seat). Sib's map version 2 and MSG sib 290: "join 2", Prove2Me's Paper 1 algebra to the occupant's words.
 K2's readout equivalence is the master's Def_APFPaper5_K2_ClosedBoundary (ContextEq over Paper 1's words, every word
 allowed as prefix and suffix), unchanged. Sib's side pass 13 (carried beside this row) gives the matrices and
 act_alike_iff_equal.
status: PROVED (standard axioms).
statement: in words. Take the occupant of two rings (row 551), its three moves as the fragments of Paper 1's words at
 one boundary, every word defined, and the readout the number the word leaves (call 8).
 1. K2's own readout equivalence of two words is: the same number out at every number in.
 2. A word, read in the complex numbers, acts as its matrix (the product of its moves' matrices, first move first).
 3. So K2's readout equivalence of two words is equality of their matrices.
 4. Every word's matrix is diagonal or antidiagonal.
 5. So no word puts a number held on one ring alone onto both rings.
 6. Under this readout, the common knock (ring 0, then ring 1) is told apart from no move.
note: What it does. It joins Sib's side pass 14 to the master's own K2 definition: K2's readout classes of the
 occupant's words are their matrices. Clauses 4 to 6 of Paper 5 are then said, at one place, on the master's
 definitions (with Sib's 13 and 14: the real algebra is every complex 2x2 matrix; walking back is the adjoint).
 Two cautions, typed. (a) Statements 4 and 5: the words themselves are diagonal or antidiagonal (by hand: 32
 matrices). "Every complex map" is the real algebra of their combinations, not a move the occupant makes: its own
 moves never superpose its two rings. (b) Statement 6: the readout taken here, the number itself, sees the common
 knock; records do not (row 559, a hold keeps no record; clause 24). Readout classes by records would be coarser.
 Which readout a K2 end should use is a typing question for the author and the seats.
 What it does not do. It is one place and one occupant of two rings: not the K2 end of record. It uses the heading
 turn, record 144's sentence, not on the BASIS 44 list: an end that used it would add one item unless it is derived.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TheOccupantsThreeMovesAsPaper1FragmentsAtOneBoundaryAWordRunOnTheNumberFirstMoveFirstItsReadoutItsMatrixAndDiagonalOrAntidiagonal
import Theorems.Thm_APFOccupant_at_a_place_the_occupants_words_on_two_rings_generate_every_complex_map_their_reverses_are_adjoints_and_words_are_one_exactly_when_they_act_alike

set_option autoImplicit false

namespace APFOccupant.WordsAtK2

open APFPaper1.Continuation APFOccupant.TwoRings APFOccupant.ReadoutEq APFOccupant.Readout Matrix

theorem runW_append {a b c : Unit} (w : Word MoveFrag a b) (u : Word MoveFrag b c) (x : Two) :
    runW (w.append u) x = runW u (runW w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons f w ih => exact ih u (doMove f x)

/-- **1. K2's own readout equivalence on the occupant's words is: the same number out at every number in.** -/
theorem k2_readout_equivalence_is_the_same_number_out {a b : Unit} (W W' : Word MoveFrag a b) :
    APFPaper5.K2.ReadoutEq (Raw := fun _ => Two) runsAlways readNum W W' ↔ ∀ x, runW W x = runW W' x := by
  constructor
  · intro h x
    have := (h a b (Word.nil a) (Word.nil b) x trivial trivial).2 trivial trivial
    simpa [readNum, sandwich, Word.append, runW_append, runW] using this
  · intro h g c P S x _ _
    refine ⟨Iff.rfl, fun _ _ => ?_⟩
    simp [readNum, sandwich, runW_append, h]

theorem toCT_doMove (f : Move) (x : Two) : toCT (doMove f x) = mat f *ᵥ toCT x := by
  cases f
  · simp only [doMove, knock0, toCT, mat]; rw [knock0_acts]; rfl
  · simp only [doMove, knock1, toCT, mat]; rw [knock1_acts]; rfl
  · simp only [doMove, turnHeadings, toCT, mat]; rw [turn_acts]

/-- **2. A word read in the complex numbers acts as its matrix.** -/
theorem a_word_acts_as_its_matrix {a b : Unit} (W : Word MoveFrag a b) (x : Two) :
    toCT (runW W x) = matW W *ᵥ toCT x := by
  induction W generalizing x with
  | nil => simp [runW, matW]
  | cons f w ih => simp [runW, matW, ih, toCT_doMove, Matrix.mulVec_mulVec]

theorem toCT_injective : Function.Injective toCT := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [toCT, toC, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Two.ext (GaussianInt.toComplex_injective h0) (GaussianInt.toComplex_injective h1)

/-- **3. So K2's readout equivalence on the occupant's words is equality of their matrices.** -/
theorem k2_readout_equivalence_is_equality_of_matrices {a b : Unit} (W W' : Word MoveFrag a b) :
    APFPaper5.K2.ReadoutEq (Raw := fun _ => Two) runsAlways readNum W W' ↔ matW W = matW W' := by
  rw [k2_readout_equivalence_is_the_same_number_out]
  constructor
  · intro h
    refine (act_alike_iff_equal _ _).1 fun u v => ?_
    have := congrArg toCT (h ⟨u, v⟩)
    rwa [a_word_acts_as_its_matrix, a_word_acts_as_its_matrix] at this
  · intro h x
    apply toCT_injective
    rw [a_word_acts_as_its_matrix, a_word_acts_as_its_matrix, h]

/-- **4. Every word's matrix is diagonal or antidiagonal.** -/
theorem every_words_matrix_is_diagonal_or_antidiagonal {a b : Unit} (W : Word MoveFrag a b) :
    DiagOrAnti (matW W) := by
  induction W with
  | nil => left; simp [matW]
  | cons f w ih =>
    rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases f <;>
      simp [DiagOrAnti, matW, mat, K0, K1, T, Matrix.mul_apply, Fin.sum_univ_two, h1, h2]

/-- **5. No word of the three moves puts a number held on one ring alone onto both rings.** -/
theorem no_word_spreads_one_ring_over_two {a b : Unit} (W : Word MoveFrag a b) (z : GaussianInt) :
    (runW W ⟨z, 0⟩).u = 0 ∨ (runW W ⟨z, 0⟩).v = 0 := by
  have e := a_word_acts_as_its_matrix W ⟨z, 0⟩
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  simp [toCT, toC, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
  rcases every_words_matrix_is_diagonal_or_antidiagonal W with ⟨_, h⟩ | ⟨h, _⟩
  · right; rw [h, zero_mul] at e1; exact GaussianInt.toComplex_injective (e1.trans (map_zero _).symm)
  · left; rw [h, zero_mul] at e0; exact GaussianInt.toComplex_injective (e0.trans (map_zero _).symm)

/-- **6. Under this readout the common knock (knock ring 0, then ring 1) is told apart from no move.** -/
theorem the_common_knock_is_told_apart_from_no_move :
    ¬ APFPaper5.K2.ReadoutEq (Raw := fun _ => Two) runsAlways readNum
      (Word.cons (Frag := MoveFrag) (g := ()) (h := ()) Move.k0 (Word.cons (Frag := MoveFrag) (g := ()) (h := ()) Move.k1 (Word.nil ())))
      (Word.nil ()) := by
  rw [k2_readout_equivalence_is_equality_of_matrices]
  intro h
  have := congrFun (congrFun h 0) 0
  simp [matW, mat, APFOccupant.Readout.K0, APFOccupant.Readout.K1, Matrix.mul_apply, Fin.sum_univ_two] at this
  have h1 := congrArg Complex.re this
  simp at h1
end APFOccupant.WordsAtK2
