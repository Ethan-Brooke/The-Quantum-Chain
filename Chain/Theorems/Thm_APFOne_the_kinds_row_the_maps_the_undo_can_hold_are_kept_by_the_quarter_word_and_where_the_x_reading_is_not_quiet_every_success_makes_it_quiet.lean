/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 322, 2026-12-01; not gated, not reviewed)
name: APFOne_the_kinds_row_the_maps_the_undo_can_hold_are_kept_by_the_quarter_word_and_where_the_x_reading_is_not_quiet_every_success_makes_it_quiet
title: The kinds row. The maps the undo can hold are kept by the quarter word, and where the x-reading is not quiet,
 every success makes it quiet
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-01 07:02 Pacific: "She's building it". Sib's MSG_330 (06:59), ask 2; her
 MSG_333 (07:26), section 3, items 1 to 3; her NOTE of 06:57, section 4 (the count of abort.py and abort2.py). Sib's
 row 221 (Quiet). This pass's Def (unit4, flatG, straightG, crossedG, kindG, pivK, IsKind, axTab, rowsEven, mul2,
 isMul, findU, shapeOf, OfShape). Pass
 297's table (qwGtab, qwKtab, qwBranch, quarterNext, quarterRaw; map_cC_XY, quarterRaw_K, scale_ne_zero). Pass 314's
 xread_rows. Sib's coins (rClass_XYZ, readCoin_turned, readCoin_fit, worldXread_eq, fin3_cases, tc_eq) and the
 bridge's cpart_iPow.
status: THEOREMS, from the files named. The tables are checked by decision over the Gaussian whole numbers, in the
 kernel (decide +kernel).
statement:
 1. mul2_eq, isMul_eq, ofShape_mul: the tables' product is the product; a map passing the table's test is a
    Gaussian whole number not nought times a shape.
 2. kinds_0_0_0 to kinds_2_1_1, kinds_table, even_unless_flat: at each of the twelve class places, for each of the
    twenty-four shapes whose rows through the reading's axis there are not of one norm each, after each of the
    sixteen successes the success's table map times it has rows of one norm each through the axis at the next class
    place; and the straight and crossed shapes always have rows of one norm each.
 3. table_kind, shape_mul_0 to shape_mul_2, shape_mul, kept_table: each of the thirty-two table maps at each class
    place is a Gaussian whole number not nought times a shape; each shape times each shape is too; so each table map
    times a shape is too.
 4. axis_class, axis_world, qwKtab_map, success_flag, next_success: the x-reading's axis at every place is its class
    place's; the quarter word's complex table is the Gaussian one; its first sixteen branches are successes, which
    move the place by the branch's step and turn the context.
 5. xread_corner, corner_mul_apply, quiet_of, rows_of_not_quiet, rowAxis_entry, rows_iff, rowsEven_iff: each
    x-reading branch is a multiple of a column beside a row on the axis; quiet is a statement on the two rows through
    the axis; for a scalar not nought times a Gaussian map, the rows' sizes are the Gaussian norms.
 6. the_kinds_row: for every sem whose instrument 1 is the one world's x-reading and instrument 2 its quarter word,
    at every situation s, for every scalar g not nought and every shape: if g times the shape is not quiet for the
    x-reading at s, then for every success j (j < 16), the quarter word's branch map j times it is quiet for the
    x-reading at the branch's next situation.
 7. Sib's three items (MSG_333, section 3), for every such sem:
    one_is_kind: one is of the kind.
    kind_kept: if G is of the kind, so is every branch map of the quarter word at any situation times G.
    kind_quiet_after_success: if G is of the kind and is not quiet for the x-reading at s, then for every success j,
    the branch map j times G is quiet for the x-reading at the branch's next situation.
    straight_crossed_quiet: a straight or crossed shape times a scalar not nought is quiet at every situation.
note: It is Sib's kinds row (MSG_330, ask 2, and MSG_333, section 3), with her row 221's Quiet. The kind takes the
 straight and crossed maps with fourth-root ratios as well as the flat ones: twenty-four shapes up to a scalar. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No
 claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheKindOfMapsTheUndoCanHoldFlatStraightOrCrossedWithFourthRootRatiosTimesAScalarNotNoughtTheReadingsAxisAndRowsOfOneSize
import Theorems.Thm_APFOne_at_each_of_the_twelve_class_places_the_quarter_words_successes_are_a_unit_times_a_turn_a_quarter_turn_twice_over_and_a_sign_and_its_misses_are_unitary
import Theorems.Thm_APFOne_at_every_situation_either_way_carrying_the_quarter_words_raw_instrument_sums_to_one_and_has_the_quarter_turns_shape_its_successes_weighing_two_thirds
import Theorems.Thm_APFOne_each_branch_of_the_x_reading_is_a_multiple_of_a_row_on_a_unit_axis_so_for_the_one_world_only_prep_is_left_for_KProcessUnitary_on_the_joint
import Theorems.Thm_APFSib_the_try_through_one_helper_has_a_form_whose_paths_are_told_their_maps_a_path_with_both_meetings_is_CZ_up_to_turns_and_a_path_with_one_meeting_read_where_it_is_quiet_is_a_turn

set_option autoImplicit false

open Matrix APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw
  APFOne.Kinds APFBridge APFSib.CZResource APFSib.OneTry

namespace APFOne.KindsThm

theorem mul2_eq (A B : Matrix (Fin 2) (Fin 2) GaussianInt) : mul2 A B = A * B := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [mul2, Matrix.mul_apply, Fin.sum_univ_two]

theorem isMul_eq (M N : Matrix (Fin 2) (Fin 2) GaussianInt) (z : GaussianInt) (h : isMul M N z) : M = z • N := by
  obtain ⟨h00, h01, h10, h11⟩ := h
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [h00, h01, h10, h11]

theorem ofShape_mul (M : Matrix (Fin 2) (Fin 2) GaussianInt) (h : OfShape M) :
    ∃ z : GaussianInt, z ≠ 0 ∧ ∃ (k : Fin 3) (ia ib : Fin 4), M = z • kindG k ia ib :=
  ⟨_, h.1, _, _, _, isMul_eq _ _ _ h.2⟩

/-- **The table at a class place.** For each shape whose rows through the reading there are not even, the map
after each of the sixteen successes has even rows at the next class place. -/
theorem kinds_0_0_0 : ∀ (k : Fin 3) (ia ib : Fin 4) (j : Fin 16), ¬ rowsEven (axTab 0 0 0) (kindG k ia ib) →
    rowsEven (axTab (0 + 1) ((0 + (qwBranch 0 (Fin.castAdd 16 j)).2.2.1.x) % 2)
        ((0 + (qwBranch 0 (Fin.castAdd 16 j)).2.2.1.y) % 2))
      (mul2 (qwGtab 0 0 0 (Fin.castAdd 16 j)) (kindG k ia ib)) := by
  decide +kernel

/-- The same at the next class place. -/
theorem kinds_0_0_1 : ∀ (k : Fin 3) (ia ib : Fin 4) (j : Fin 16), ¬ rowsEven (axTab 0 0 1) (kindG k ia ib) →
    rowsEven (axTab (0 + 1) ((0 + (qwBranch 0 (Fin.castAdd 16 j)).2.2.1.x) % 2)
        ((1 + (qwBranch 0 (Fin.castAdd 16 j)).2.2.1.y) % 2))
      (mul2 (qwGtab 0 0 1 (Fin.castAdd 16 j)) (kindG k ia ib)) := by
  decide +kernel

/-- The same at the next class place. -/
theorem kinds_0_1_0 : ∀ (k : Fin 3) (ia ib : Fin 4) (j : Fin 16), ¬ rowsEven (axTab 0 1 0) (kindG k ia ib) →
    rowsEven (axTab (0 + 1) ((1 + (qwBranch 0 (Fin.castAdd 16 j)).2.2.1.x) % 2)
        ((0 + (qwBranch 0 (Fin.castAdd 16 j)).2.2.1.y) % 2))
      (mul2 (qwGtab 0 1 0 (Fin.castAdd 16 j)) (kindG k ia ib)) := by
  decide +kernel

/-- The same at the next class place. -/
theorem kinds_0_1_1 : ∀ (k : Fin 3) (ia ib : Fin 4) (j : Fin 16), ¬ rowsEven (axTab 0 1 1) (kindG k ia ib) →
    rowsEven (axTab (0 + 1) ((1 + (qwBranch 0 (Fin.castAdd 16 j)).2.2.1.x) % 2)
        ((1 + (qwBranch 0 (Fin.castAdd 16 j)).2.2.1.y) % 2))
      (mul2 (qwGtab 0 1 1 (Fin.castAdd 16 j)) (kindG k ia ib)) := by
  decide +kernel

/-- The same at the next class place. -/
theorem kinds_1_0_0 : ∀ (k : Fin 3) (ia ib : Fin 4) (j : Fin 16), ¬ rowsEven (axTab 1 0 0) (kindG k ia ib) →
    rowsEven (axTab (1 + 1) ((0 + (qwBranch 1 (Fin.castAdd 16 j)).2.2.1.x) % 2)
        ((0 + (qwBranch 1 (Fin.castAdd 16 j)).2.2.1.y) % 2))
      (mul2 (qwGtab 1 0 0 (Fin.castAdd 16 j)) (kindG k ia ib)) := by
  decide +kernel

/-- The same at the next class place. -/
theorem kinds_1_0_1 : ∀ (k : Fin 3) (ia ib : Fin 4) (j : Fin 16), ¬ rowsEven (axTab 1 0 1) (kindG k ia ib) →
    rowsEven (axTab (1 + 1) ((0 + (qwBranch 1 (Fin.castAdd 16 j)).2.2.1.x) % 2)
        ((1 + (qwBranch 1 (Fin.castAdd 16 j)).2.2.1.y) % 2))
      (mul2 (qwGtab 1 0 1 (Fin.castAdd 16 j)) (kindG k ia ib)) := by
  decide +kernel

/-- The same at the next class place. -/
theorem kinds_1_1_0 : ∀ (k : Fin 3) (ia ib : Fin 4) (j : Fin 16), ¬ rowsEven (axTab 1 1 0) (kindG k ia ib) →
    rowsEven (axTab (1 + 1) ((1 + (qwBranch 1 (Fin.castAdd 16 j)).2.2.1.x) % 2)
        ((0 + (qwBranch 1 (Fin.castAdd 16 j)).2.2.1.y) % 2))
      (mul2 (qwGtab 1 1 0 (Fin.castAdd 16 j)) (kindG k ia ib)) := by
  decide +kernel

/-- The same at the next class place. -/
theorem kinds_1_1_1 : ∀ (k : Fin 3) (ia ib : Fin 4) (j : Fin 16), ¬ rowsEven (axTab 1 1 1) (kindG k ia ib) →
    rowsEven (axTab (1 + 1) ((1 + (qwBranch 1 (Fin.castAdd 16 j)).2.2.1.x) % 2)
        ((1 + (qwBranch 1 (Fin.castAdd 16 j)).2.2.1.y) % 2))
      (mul2 (qwGtab 1 1 1 (Fin.castAdd 16 j)) (kindG k ia ib)) := by
  decide +kernel

/-- The same at the next class place. -/
theorem kinds_2_0_0 : ∀ (k : Fin 3) (ia ib : Fin 4) (j : Fin 16), ¬ rowsEven (axTab 2 0 0) (kindG k ia ib) →
    rowsEven (axTab (2 + 1) ((0 + (qwBranch 2 (Fin.castAdd 16 j)).2.2.1.x) % 2)
        ((0 + (qwBranch 2 (Fin.castAdd 16 j)).2.2.1.y) % 2))
      (mul2 (qwGtab 2 0 0 (Fin.castAdd 16 j)) (kindG k ia ib)) := by
  decide +kernel

/-- The same at the next class place. -/
theorem kinds_2_0_1 : ∀ (k : Fin 3) (ia ib : Fin 4) (j : Fin 16), ¬ rowsEven (axTab 2 0 1) (kindG k ia ib) →
    rowsEven (axTab (2 + 1) ((0 + (qwBranch 2 (Fin.castAdd 16 j)).2.2.1.x) % 2)
        ((1 + (qwBranch 2 (Fin.castAdd 16 j)).2.2.1.y) % 2))
      (mul2 (qwGtab 2 0 1 (Fin.castAdd 16 j)) (kindG k ia ib)) := by
  decide +kernel

/-- The same at the next class place. -/
theorem kinds_2_1_0 : ∀ (k : Fin 3) (ia ib : Fin 4) (j : Fin 16), ¬ rowsEven (axTab 2 1 0) (kindG k ia ib) →
    rowsEven (axTab (2 + 1) ((1 + (qwBranch 2 (Fin.castAdd 16 j)).2.2.1.x) % 2)
        ((0 + (qwBranch 2 (Fin.castAdd 16 j)).2.2.1.y) % 2))
      (mul2 (qwGtab 2 1 0 (Fin.castAdd 16 j)) (kindG k ia ib)) := by
  decide +kernel

/-- The same at the next class place. -/
theorem kinds_2_1_1 : ∀ (k : Fin 3) (ia ib : Fin 4) (j : Fin 16), ¬ rowsEven (axTab 2 1 1) (kindG k ia ib) →
    rowsEven (axTab (2 + 1) ((1 + (qwBranch 2 (Fin.castAdd 16 j)).2.2.1.x) % 2)
        ((1 + (qwBranch 2 (Fin.castAdd 16 j)).2.2.1.y) % 2))
      (mul2 (qwGtab 2 1 1 (Fin.castAdd 16 j)) (kindG k ia ib)) := by
  decide +kernel

/-- **The table.** At each class place, for each of the twenty-four shapes whose rows through the reading there are
not even, the map after each of the sixteen successes has even rows at the success's next class place. -/
theorem kinds_table : ∀ c : Fin 3, ∀ x ∈ ({0, 1} : Finset ℤ), ∀ y ∈ ({0, 1} : Finset ℤ), ∀ (k : Fin 3) (ia ib : Fin 4)
    (j : Fin 16), ¬ rowsEven (axTab c x y) (kindG k ia ib) →
      rowsEven (axTab (c + 1) ((x + (qwBranch c (Fin.castAdd 16 j)).2.2.1.x) % 2)
          ((y + (qwBranch c (Fin.castAdd 16 j)).2.2.1.y) % 2))
        (qwGtab c x y (Fin.castAdd 16 j) * kindG k ia ib) := by
  intro c x hx y hy k ia ib j h
  rw [← mul2_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases fin3_cases c with rfl | rfl | rfl <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact kinds_0_0_0 k ia ib j h
  · exact kinds_0_0_1 k ia ib j h
  · exact kinds_0_1_0 k ia ib j h
  · exact kinds_0_1_1 k ia ib j h
  · exact kinds_1_0_0 k ia ib j h
  · exact kinds_1_0_1 k ia ib j h
  · exact kinds_1_1_0 k ia ib j h
  · exact kinds_1_1_1 k ia ib j h
  · exact kinds_2_0_0 k ia ib j h
  · exact kinds_2_0_1 k ia ib j h
  · exact kinds_2_1_0 k ia ib j h
  · exact kinds_2_1_1 k ia ib j h

/-- The straight and crossed shapes have even rows through the reading at every class place. -/
theorem even_unless_flat : ∀ c : Fin 3, ∀ x ∈ ({0, 1} : Finset ℤ), ∀ y ∈ ({0, 1} : Finset ℤ), ∀ (k : Fin 3)
    (ia ib : Fin 4), k ≠ 0 → rowsEven (axTab c x y) (kindG k ia ib) := by
  decide +kernel

/-- **Each table map is of the kind.** At each class place, each of the thirty-two table maps of the quarter word is
its one-entry, not nought, times a shape. -/
theorem table_kind : ∀ c : Fin 3, ∀ x ∈ ({0, 1} : Finset ℤ), ∀ y ∈ ({0, 1} : Finset ℤ), ∀ j : Fin 32,
    OfShape (qwGtab c x y j) := by
  decide +kernel

/-- **The shapes are closed under products,** the flat shapes on the left. Each flat shape times each shape is its
one-entry, not nought, times a shape. -/
theorem shape_mul_0 : ∀ (ia ib : Fin 4) (k2 : Fin 3) (ia2 ib2 : Fin 4),
    OfShape (mul2 (kindG 0 ia ib) (kindG k2 ia2 ib2)) := by
  decide +kernel

/-- The same, the straight shapes on the left. -/
theorem shape_mul_1 : ∀ (ia ib : Fin 4) (k2 : Fin 3) (ia2 ib2 : Fin 4),
    OfShape (mul2 (kindG 1 ia ib) (kindG k2 ia2 ib2)) := by
  decide +kernel

/-- The same, the crossed shapes on the left. -/
theorem shape_mul_2 : ∀ (ia ib : Fin 4) (k2 : Fin 3) (ia2 ib2 : Fin 4),
    OfShape (mul2 (kindG 2 ia ib) (kindG k2 ia2 ib2)) := by
  decide +kernel

/-- **The shapes are closed under products.** Each shape times each shape is its one-entry, not nought, times a
shape. -/
theorem shape_mul (k : Fin 3) (ia ib : Fin 4) (k2 : Fin 3) (ia2 ib2 : Fin 4) :
    OfShape (mul2 (kindG k ia ib) (kindG k2 ia2 ib2)) := by
  rcases fin3_cases k with rfl | rfl | rfl
  · exact shape_mul_0 ia ib k2 ia2 ib2
  · exact shape_mul_1 ia ib k2 ia2 ib2
  · exact shape_mul_2 ia ib k2 ia2 ib2

/-- **The kind is kept by the table.** At each class place, each of the thirty-two table maps times a shape is a
Gaussian whole number not nought times a shape. -/
theorem kept_table (c : Fin 3) (x y : ℤ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (j : Fin 32) (k : Fin 3)
    (ia ib : Fin 4) : ∃ z : GaussianInt, z ≠ 0 ∧ ∃ (k' : Fin 3) (ia' ib' : Fin 4),
      qwGtab c x y j * kindG k ia ib = z • kindG k' ia' ib' := by
  have hx' : x ∈ ({0, 1} : Finset ℤ) := by rcases hx with h | h <;> simp [h]
  have hy' : y ∈ ({0, 1} : Finset ℤ) := by rcases hy with h | h <;> simp [h]
  obtain ⟨z1, hz1, k1, ia1, ib1, h1⟩ := ofShape_mul _ (table_kind c x hx' y hy' j)
  obtain ⟨z2, hz2, k2, ia2, ib2, h2⟩ := ofShape_mul _ (shape_mul k1 ia1 ib1 k ia ib)
  refine ⟨z1 * z2, mul_ne_zero hz1 hz2, k2, ia2, ib2, ?_⟩
  rw [h1, Matrix.smul_mul, ← mul2_eq, h2, smul_smul]

theorem axis_class (c : Fin 3) (x y : ℤ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    star (cpart true (rClass c x y)) * cpart false (rClass c x y) = GaussianInt.toComplex (axTab c x y) := by
  rcases fin3_cases c with rfl | rfl | rfl <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp only [rClass_000, rClass_001, rClass_010, rClass_011, rClass_100, rClass_101, rClass_110, rClass_111,
      rClass_200, rClass_201, rClass_210, rClass_211] <;>
    apply Complex.ext <;> simp [cpart, axTab, tc_eq]

theorem axis_world (c : Fin 3) (p : V3) :
    star (cpart true (readCoin c p)) * cpart false (readCoin c p) =
      GaussianInt.toComplex (axTab c (p.x % 2) (p.y % 2)) := by
  obtain ⟨n, hn⟩ := readCoin_turned c p
  rw [hn, cpart_iPow, cpart_iPow, ← axis_class c _ _ (Int.emod_two_eq_zero_or_one p.x)
    (Int.emod_two_eq_zero_or_one p.y)]
  have hI : star (Complex.I ^ n.val) * Complex.I ^ n.val = 1 := by
    rw [star_pow, ← mul_pow]
    simp
  rw [star_mul', mul_mul_mul_comm, hI, one_mul]

theorem qwKtab_map (c : Fin 3) (x y : ℤ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (j : Fin 32) :
    qwKtab c x y j = (qwGtab c x y j).map GaussianInt.toComplex := by
  rcases fin3_cases c with rfl | rfl | rfl <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact map_c0_00 j
  · exact map_c0_01 j
  · exact map_c0_10 j
  · exact map_c0_11 j
  · exact map_c1_00 j
  · exact map_c1_01 j
  · exact map_c1_10 j
  · exact map_c1_11 j
  · exact map_c2_00 j
  · exact map_c2_01 j
  · exact map_c2_10 j
  · exact map_c2_11 j

theorem success_flag : ∀ (c : Fin 3) (j : Fin 16), (qwBranch c (Fin.castAdd 16 j)).1 = true := by decide

theorem next_success (s : Sit) (j : Fin 16) :
    quarterNext s (Fin.castAdd 16 j) =
      (s.1, s.2.1 + 1, APFOne.TubeForm.vadd s.2.2 (qwBranch s.2.1 (Fin.castAdd 16 j)).2.2.1) := by
  unfold quarterNext
  rw [if_pos (success_flag _ _)]

theorem xread_corner (sem : (s : Sit) → Fin 4 → APFSib.Fragment.Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (x : Sit) (j : Fin (sem x 1).n) :
    ∃ (κ : ℂ) (y : Fin 2 → ℂ) (m : Bool), (sem x 1).K j = κ • vecMulVec y
      (rowAxis m (star (cpart true (readCoin x.2.1 x.2.2)) * cpart false (readCoin x.2.1 x.2.2))) := by
  obtain ⟨hA, hB, hv⟩ := readCoin_fit x.2.1 x.2.2
  have key : ∀ R : RawInst Sit, R = xreadRaw (x.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (x.2.1 + 1)) (qAxis x.2.1)
      (APFOne.TubeForm.tubeFormLinks (qAxis x.2.1)) x.2.2 (readCoin x.2.1 x.2.2) (scale 8)
      (fun q => (x.1, x.2.1 + 1, q)) → ∀ j : Fin R.n, ∃ (κ : ℂ) (y : Fin 2 → ℂ) (m : Bool), R.K j = κ •
        vecMulVec y (rowAxis m (star (cpart true (readCoin x.2.1 x.2.2)) * cpart false (readCoin x.2.1 x.2.2))) := by
    intro R hR
    subst hR
    intro j
    obtain ⟨κ, h⟩ := APFOne.ReadAxisThm.xread_rows _ _ _ _ _ _ _ _ (APFOne.ReadAxisThm.unit_of_normSq _ hA)
      (APFOne.ReadAxisThm.unit_of_normSq _ hB) hv j
    exact ⟨κ, _, _, h⟩
  exact key _ ((h1 x).trans (worldXread_eq x)) j

theorem corner_mul_apply (κ : ℂ) (y r : Fin 2 → ℂ) (G : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2) :
    ((κ • vecMulVec y r) * G) a b = κ * y a * (r ᵥ* G) b := by
  simp only [Matrix.mul_apply, Matrix.smul_apply, vecMulVec_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    smul_eq_mul]
  ring

theorem quiet_of (sem : (s : Sit) → Fin 4 → APFSib.Fragment.Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (x : Sit) (G : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ m : Bool, ‖(rowAxis m (star (cpart true (readCoin x.2.1 x.2.2)) * cpart false (readCoin x.2.1 x.2.2)) ᵥ*
      G) 1‖ = ‖(rowAxis m (star (cpart true (readCoin x.2.1 x.2.2)) * cpart false (readCoin x.2.1 x.2.2)) ᵥ* G) 0‖) :
    Quiet sem (fun _ => (1 : Fin 4)) x G := by
  intro k a
  obtain ⟨κ, y, m, hK⟩ := xread_corner sem h1 x k
  show ‖((sem x 1).K k * G) a 1‖ = ‖((sem x 1).K k * G) a 0‖
  rw [hK, corner_mul_apply, corner_mul_apply]
  simp only [norm_mul]
  rw [h m]

theorem rows_of_not_quiet (sem : (s : Sit) → Fin 4 → APFSib.Fragment.Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (x : Sit) (G : Matrix (Fin 2) (Fin 2) ℂ) (hq : ¬ Quiet sem (fun _ => (1 : Fin 4)) x G) :
    ∃ m : Bool, ‖(rowAxis m (star (cpart true (readCoin x.2.1 x.2.2)) * cpart false (readCoin x.2.1 x.2.2)) ᵥ*
      G) 1‖ ≠ ‖(rowAxis m (star (cpart true (readCoin x.2.1 x.2.2)) * cpart false (readCoin x.2.1 x.2.2)) ᵥ* G) 0‖ := by
  by_contra hc
  exact hq (quiet_of sem h1 x G (fun m => by
    by_contra hm
    exact hc ⟨m, hm⟩))

theorem rowAxis_entry (m : Bool) (v : ℂ) (G : Matrix (Fin 2) (Fin 2) ℂ) (b : Fin 2) :
    (rowAxis m v ᵥ* G) b = (G 0 b + (if m then v else -v) * G 1 b) / ((Real.sqrt 2 : ℝ) : ℂ) := by
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, rowAxis]
  cases m <;> simp <;> ring

theorem rows_iff (m : Bool) (vz : GaussianInt) (g : ℂ) (hg : g ≠ 0) (Gz : Matrix (Fin 2) (Fin 2) GaussianInt) :
    ‖(rowAxis m (GaussianInt.toComplex vz) ᵥ* (g • Gz.map GaussianInt.toComplex)) 1‖ =
        ‖(rowAxis m (GaussianInt.toComplex vz) ᵥ* (g • Gz.map GaussianInt.toComplex)) 0‖ ↔
      (Gz 0 1 + (if m then vz else -vz) * Gz 1 1).norm = (Gz 0 0 + (if m then vz else -vz) * Gz 1 0).norm := by
  have e : ∀ b : Fin 2, (rowAxis m (GaussianInt.toComplex vz) ᵥ* (g • Gz.map GaussianInt.toComplex)) b =
      (g / ((Real.sqrt 2 : ℝ) : ℂ)) * GaussianInt.toComplex (Gz 0 b + (if m then vz else -vz) * Gz 1 b) := by
    intro b
    rw [rowAxis_entry]
    cases m <;> simp <;> ring
  rw [e, e, norm_mul, norm_mul]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; positivity
  have hc : ‖g / ((Real.sqrt 2 : ℝ) : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (div_ne_zero hg h2)
  rw [mul_right_inj' hc]
  constructor
  · intro h
    have h' := congrArg (fun t : ℝ => t ^ 2) h
    simp only [← Complex.normSq_eq_norm_sq, normSq_toC] at h'
    exact_mod_cast h'
  · intro h
    have hn : ∀ z : GaussianInt, ‖GaussianInt.toComplex z‖ = Real.sqrt (z.norm : ℝ) := by
      intro z
      rw [← normSq_toC, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hn, hn, h]

theorem rowsEven_iff (vz : GaussianInt) (g : ℂ) (hg : g ≠ 0) (Gz : Matrix (Fin 2) (Fin 2) GaussianInt) :
    (∀ m : Bool, ‖(rowAxis m (GaussianInt.toComplex vz) ᵥ* (g • Gz.map GaussianInt.toComplex)) 1‖ =
        ‖(rowAxis m (GaussianInt.toComplex vz) ᵥ* (g • Gz.map GaussianInt.toComplex)) 0‖) ↔ rowsEven vz Gz := by
  constructor
  · intro h
    have ht := (rows_iff true vz g hg Gz).mp (h true)
    have hf := (rows_iff false vz g hg Gz).mp (h false)
    simp only [if_true, Bool.false_eq_true, if_false] at ht hf
    refine ⟨ht.symm, ?_⟩
    rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_mul, ← neg_mul]
    exact hf.symm
  · intro h m
    obtain ⟨ht, hf⟩ := h
    rw [rows_iff m vz g hg Gz]
    cases m
    · simp only [Bool.false_eq_true, if_false, neg_mul, ← sub_eq_add_neg]
      exact hf.symm
    · simp only [if_true]
      exact ht.symm

/-- **The kinds row, by shape.** For the one world's x-reading and quarter word, at every situation: a shape, times any
scalar not nought, that is not quiet for the x-reading there, is quiet for the x-reading at the quarter word's next
situation after each of its sixteen successes, once that success has acted on it. -/
theorem the_kinds_row (sem : (s : Sit) → Fin 4 → APFSib.Fragment.Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = APFOne.QuarterRaw.quarterRaw s)
    (s : Sit) (g : ℂ) (hg : g ≠ 0) (k : Fin 3) (ia ib : Fin 4)
    (hq : ¬ Quiet sem (fun _ => (1 : Fin 4)) s (g • (kindG k ia ib).map GaussianInt.toComplex))
    (j : Fin (sem s 2).n) (hj : j.val < 16) :
    Quiet sem (fun _ => (1 : Fin 4)) ((sem s 2).next j)
      ((sem s 2).K j * (g • (kindG k ia ib).map GaussianInt.toComplex)) := by
  -- the reading at s tells: the table's hypothesis
  have hx2 := Int.emod_two_eq_zero_or_one s.2.2.x
  have hy2 := Int.emod_two_eq_zero_or_one s.2.2.y
  have hnot : ¬ rowsEven (axTab s.2.1 (s.2.2.x % 2) (s.2.2.y % 2)) (kindG k ia ib) := by
    intro hev
    obtain ⟨m, hm⟩ := rows_of_not_quiet sem h1 s _ hq
    rw [axis_world] at hm
    exact hm (((rowsEven_iff _ g hg _).mpr hev) m)
  -- the quarter word at s, as the table
  have key : ∀ R : RawInst Sit, R = APFOne.QuarterRaw.quarterRaw s → ∀ j : Fin R.n, j.val < 16 →
      Quiet sem (fun _ => (1 : Fin 4)) (R.next j) (R.K j * (g • (kindG k ia ib).map GaussianInt.toComplex)) := by
    intro R hR
    subst hR
    intro j hj
    obtain ⟨mm, hmm⟩ := quarterRaw_K s
    have hjc : j = Fin.castAdd 16 ⟨j.val, hj⟩ := Fin.ext rfl
    rw [hjc]
    set j' : Fin 16 := ⟨j.val, hj⟩
    show Quiet sem (fun _ => (1 : Fin 4)) (quarterNext s (Fin.castAdd 16 j'))
      ((APFOne.QuarterRaw.quarterRaw s).K (Fin.castAdd 16 j') * (g • (kindG k ia ib).map GaussianInt.toComplex))
    rw [next_success, hmm, qwKtab_map _ _ _ hx2 hy2]
    have hmap : scale 48 • (Complex.I ^ mm (Fin.castAdd 16 j') •
        (qwGtab s.2.1 (s.2.2.x % 2) (s.2.2.y % 2) (Fin.castAdd 16 j')).map GaussianInt.toComplex) *
        (g • (kindG k ia ib).map GaussianInt.toComplex) =
        (scale 48 * Complex.I ^ mm (Fin.castAdd 16 j') * g) •
          ((qwGtab s.2.1 (s.2.2.x % 2) (s.2.2.y % 2) (Fin.castAdd 16 j') * kindG k ia ib).map
            GaussianInt.toComplex) := by
      rw [Matrix.map_mul (f := GaussianInt.toComplex)]
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    rw [hmap]
    have hc : scale 48 * Complex.I ^ mm (Fin.castAdd 16 j') * g ≠ 0 :=
      mul_ne_zero (mul_ne_zero (scale_ne_zero 48 (by norm_num)) (pow_ne_zero _ Complex.I_ne_zero)) hg
    have ht := kinds_table s.2.1 (s.2.2.x % 2) (by rcases hx2 with h | h <;> simp [h])
      (s.2.2.y % 2) (by rcases hy2 with h | h <;> simp [h]) k ia ib j' hnot
    apply quiet_of sem h1
    rw [axis_world]
    have e1 : (APFOne.TubeForm.vadd s.2.2 (qwBranch s.2.1 (Fin.castAdd 16 j')).2.2.1).x % 2 =
        (s.2.2.x % 2 + (qwBranch s.2.1 (Fin.castAdd 16 j')).2.2.1.x) % 2 := by
      simp only [APFOne.TubeForm.vadd]; omega
    have e2 : (APFOne.TubeForm.vadd s.2.2 (qwBranch s.2.1 (Fin.castAdd 16 j')).2.2.1).y % 2 =
        (s.2.2.y % 2 + (qwBranch s.2.1 (Fin.castAdd 16 j')).2.2.1.y) % 2 := by
      simp only [APFOne.TubeForm.vadd]; omega
    simp only
    rw [e1, e2]
    exact (rowsEven_iff _ _ hc _).mpr ht
  exact key _ (h2 s) j hj

/-- **Item 2, first part: one is of the kind.** -/
theorem one_is_kind : IsKind 1 := by
  refine ⟨1, one_ne_zero, 1, 0, 0, ?_⟩
  ext a b
  fin_cases a <;> fin_cases b <;> simp [kindG, straightG, unit4, tc_eq] <;> rfl

theorem map_smulG (z : GaussianInt) (M : Matrix (Fin 2) (Fin 2) GaussianInt) :
    (z • M).map GaussianInt.toComplex = GaussianInt.toComplex z • M.map GaussianInt.toComplex := by
  ext a b
  simp [Matrix.map_apply, Matrix.smul_apply]

/-- **Item 2: the kind is kept.** For the one world's quarter word: if G is of the kind, so is each of its branch maps
at any situation times G. -/
theorem kind_kept (sem : (s : Sit) → Fin 4 → APFSib.Fragment.Inst Sit)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = APFOne.QuarterRaw.quarterRaw s)
    (s : Sit) (G : Matrix (Fin 2) (Fin 2) ℂ) (hG : IsKind G) (j : Fin (sem s 2).n) :
    IsKind ((sem s 2).K j * G) := by
  obtain ⟨g, hg, k, ia, ib, rfl⟩ := hG
  have hx2 := Int.emod_two_eq_zero_or_one s.2.2.x
  have hy2 := Int.emod_two_eq_zero_or_one s.2.2.y
  have key : ∀ R : RawInst Sit, R = APFOne.QuarterRaw.quarterRaw s → ∀ j : Fin R.n,
      IsKind (R.K j * (g • (kindG k ia ib).map GaussianInt.toComplex)) := by
    intro R hR
    subst hR
    intro j
    obtain ⟨mm, hmm⟩ := quarterRaw_K s
    obtain ⟨z, hz, k', ia', ib', he⟩ := kept_table s.2.1 (s.2.2.x % 2) (s.2.2.y % 2) hx2 hy2 j k ia ib
    refine ⟨scale 48 * Complex.I ^ mm j * g * GaussianInt.toComplex z, ?_, k', ia', ib', ?_⟩
    · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (scale_ne_zero 48 (by norm_num))
        (pow_ne_zero _ Complex.I_ne_zero)) hg) ?_
      intro h0
      exact hz (GaussianInt.toComplex_injective (by rw [h0, map_zero]))
    · show (APFOne.QuarterRaw.quarterRaw s).K j * _ = _
      rw [hmm j, qwKtab_map _ _ _ hx2 hy2 j]
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
        ← Matrix.map_mul (f := GaussianInt.toComplex), he, map_smulG, smul_smul]
  exact key _ (h2 s) j

/-- The straight and crossed shapes, times a scalar not nought, are quiet for the x-reading at every situation. -/
theorem straight_crossed_quiet (sem : (s : Sit) → Fin 4 → APFSib.Fragment.Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (s : Sit) (g : ℂ) (hg : g ≠ 0) (k : Fin 3) (hk : k ≠ 0) (ia ib : Fin 4) :
    Quiet sem (fun _ => (1 : Fin 4)) s (g • (kindG k ia ib).map GaussianInt.toComplex) := by
  have hx2 := Int.emod_two_eq_zero_or_one s.2.2.x
  have hy2 := Int.emod_two_eq_zero_or_one s.2.2.y
  apply quiet_of sem h1
  rw [axis_world]
  exact (rowsEven_iff _ _ hg _).mpr (even_unless_flat s.2.1 (s.2.2.x % 2)
    (by rcases hx2 with h | h <;> simp [h]) (s.2.2.y % 2) (by rcases hy2 with h | h <;> simp [h]) k ia ib hk)

/-- **Item 3: where the reading is not quiet, a success makes it quiet.** For the one world's x-reading and quarter
word: if G is of the kind and is not quiet for the x-reading at s, then for every success j, the quarter word's branch
map j times G is quiet for the x-reading at the branch's next situation. -/
theorem kind_quiet_after_success (sem : (s : Sit) → Fin 4 → APFSib.Fragment.Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = APFOne.QuarterRaw.quarterRaw s)
    (s : Sit) (G : Matrix (Fin 2) (Fin 2) ℂ) (hG : IsKind G)
    (hq : ¬ Quiet sem (fun _ => (1 : Fin 4)) s G) (j : Fin (sem s 2).n) (hj : j.val < 16) :
    Quiet sem (fun _ => (1 : Fin 4)) ((sem s 2).next j) ((sem s 2).K j * G) := by
  obtain ⟨g, hg, k, ia, ib, rfl⟩ := hG
  exact the_kinds_row sem h1 h2 s g hg k ia ib hq j hj

end APFOne.KindsThm
