/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_under_the_tube_form_at_every_place_the_record_weights_of_one_way_and_the_joint_are_the_single_links_so_K2s_clauses_4_6_7a_8_10_and_12_hold_at_every_place
title: The builder's half of Amendment C's step 2. Under the tube form, at each of the four classes six ticks and the word with a making partway act at the class place by matrices written out; a word moved by an even step acts at the moved place by the same matrix, so at every place each of one way's contexts acts by its class's matrix; both ways' words on a joint held with both ways at a place act column by column; at every place the row each context reads is the single link's row turned by a number of size one, so every one-way and joint record weight at every place is the single link's at the origin and every place reads the single link's four effects; and so K2's clauses 4, 6, 7 (a), 8, 10 and 12 hold at every place, for one way and for the joint
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 14:58 Pacific: "Proceed", of this seat's split for Amendment C's
 step 2 (MSG_085, 14:55): this seat types the joint under the tube form and K2's clauses at each class; 15:28: "Ok,
 back to work". Ruling of call 35. Pass 249 (the tube form, moved words, the tube form read from moved places has
 its loop counts); pass 240 (links with the same loop counts are one turn apart); pass 245 (runThrough_turned);
 pass 246 (K2's clauses at the single link, both ways' matrices, the sixteen weights, the dual pieces); Sib's K2
 files at a place (the adjoint, clause 8, the states). This seat's script of pass 248 (the matrices at each class).
status: Theorems about the SUPPLIED world of record under the tube form, its supplied fragments, and the maps of a
 joint at a place. Nothing is derived from the inputs. Both ways are at the same place. Two ways at two places are
 not typed here.
statement: in words.
 1. At each class place, (0, 0, 0), (1, 0, 0), (0, 1, 0) and (1, 1, 0), six ticks act at the place by F00, F10,
    F01 and F11, and the word with a making partway by P00, P10, P01 and P11.
 2. A word moved by a step whose first two coordinates are even acts at the moved place by the matrix by which it
    acts at its starting place. So at every place each of one way's four contexts acts by its class's matrix.
 3. Both ways' words on a joint held with both ways at one place act there column by column, and the joint's
    weight at the place, at the corner both closing makings keep, is the corner after the two ways' matrices.
 4. At every place the row each context reads is the row the single link's context reads at the origin, times a
    complex number of size one. So the four weights one way leaves at every place, and the sixteen the joint
    leaves there, are those of the single link at the origin; and every place reads the single link's four
    effects.
 5. Clause 7 (a) at every place: the four weights tell numbers apart, and the sixteen tell held joints apart,
    exactly up to a complex multiple.
 6. Clause 4 at every place: the actions there, each word read by a making, generate every complex map of the
    joint, and what commutes with them all is a plus b times the common quarter turn.
 7. Clause 10 at every place: the makings are self-adjoint idempotents, each context acts by its matrix, and the
    partway context reads, over eight, the single link's self-adjoint idempotent, which does not commute with the
    making.
 8. The theorem of record joins 4 to 7 with clause 6 (adjoints), clause 8 (the two-ended score separates maps) and
    clause 12 (each held joint gives a positive unital state).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K2, or any of its clauses, is discharged. Nothing here says a weight, a state or
 a share is a probability. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheJointUnderTheTubeFormTheMatricesOfEachClassTheWordsOfBothWaysAtAnyPlaceAndTheWeightsTheyLeave
import Theorems.Thm_APFOne_the_tube_form_has_a_loop_count_of_one_on_every_even_square_every_place_reads_as_one_of_four_classes_and_from_every_place_six_ticks_see_the_mirror
import Theorems.Thm_APFOne_with_one_link_of_count_one_K2s_clauses_4_6_7a_8_10_and_12_at_a_place_of_the_one_world_for_one_way_and_the_joint_from_the_worlds_own_words

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links Matrix Complex APFSib.Place APFOne.Mirror APFOne.TubeForm

namespace APFOne.TubeJoint

theorem six_ticks_at_the_class_place_00 (v : Num4) :
    cpart (runThrough tubeFormLinks sixTickList (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩) = F00 *ᵥ cpart v := by
  simp only [APFOne.Mirror.sixTickList, APFOne.Mirror.runThrough, tickThrough, tubeFormLinks,
    APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt,
    V3.mk.injEq]
  norm_num
  simp only [APFOne.TubeForm.fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    APFOne.TubeForm.iPow_neg_one, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext i
  fin_cases i <;> simp [cpart, F00, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem the_partway_word_at_the_class_place_00 (v : Num4) :
    cpart (runThrough tubeFormLinks (partwayAt ⟨0, 0, 0⟩) (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩) = P00 *ᵥ cpart v := by
  simp only [partwayAt, APFOne.Mirror.runThrough, tickThrough, tubeFormLinks,
    APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt,
    V3.mk.injEq, APFOne.AtAPlace.makeAt, vadd]
  norm_num
  simp only [APFOne.TubeForm.fin_two_ne_one, if_false, neg_zero, iPow_zero,
    APFOne.TubeForm.iPow_neg_one, trueFrom, APFPaper6.MarkWorld.relay,
    APFPaper6.MarkWorld.partOn]
  ext i
  fin_cases i <;> simp [cpart, P00, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem six_ticks_at_the_class_place_10 (v : Num4) :
    cpart (runThrough tubeFormLinks sixTickList (onlyAt ⟨1, 0, 0⟩ v) ⟨1, 0, 0⟩) = F10 *ᵥ cpart v := by
  simp only [APFOne.Mirror.sixTickList, APFOne.Mirror.runThrough, tickThrough, tubeFormLinks,
    APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt,
    V3.mk.injEq]
  norm_num
  simp only [APFOne.TubeForm.fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    APFOne.TubeForm.iPow_neg_one, two_quarter_turns_are_the_sign, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext i
  fin_cases i <;> simp [cpart, F10, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem the_partway_word_at_the_class_place_10 (v : Num4) :
    cpart (runThrough tubeFormLinks (partwayAt ⟨1, 0, 0⟩) (onlyAt ⟨1, 0, 0⟩ v) ⟨1, 0, 0⟩) = P10 *ᵥ cpart v := by
  simp only [partwayAt, APFOne.Mirror.runThrough, tickThrough, tubeFormLinks,
    APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt,
    V3.mk.injEq, APFOne.AtAPlace.makeAt, vadd]
  norm_num
  simp only [APFOne.TubeForm.fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    APFOne.TubeForm.iPow_neg_one, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay,
    APFPaper6.MarkWorld.partOn]
  ext i
  fin_cases i <;> simp [cpart, P10, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem six_ticks_at_the_class_place_01 (v : Num4) :
    cpart (runThrough tubeFormLinks sixTickList (onlyAt ⟨0, 1, 0⟩ v) ⟨0, 1, 0⟩) = F01 *ᵥ cpart v := by
  simp only [APFOne.Mirror.sixTickList, APFOne.Mirror.runThrough, tickThrough, tubeFormLinks,
    APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt,
    V3.mk.injEq]
  norm_num
  simp only [APFOne.TubeForm.fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    APFOne.TubeForm.iPow_neg_one, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext i
  fin_cases i <;> simp [cpart, F01, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem the_partway_word_at_the_class_place_01 (v : Num4) :
    cpart (runThrough tubeFormLinks (partwayAt ⟨0, 1, 0⟩) (onlyAt ⟨0, 1, 0⟩ v) ⟨0, 1, 0⟩) = P01 *ᵥ cpart v := by
  simp only [partwayAt, APFOne.Mirror.runThrough, tickThrough, tubeFormLinks,
    APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt,
    V3.mk.injEq, APFOne.AtAPlace.makeAt, vadd]
  norm_num
  simp only [APFOne.TubeForm.fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay,
    APFPaper6.MarkWorld.partOn]
  ext i
  fin_cases i <;> simp [cpart, P01, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem six_ticks_at_the_class_place_11 (v : Num4) :
    cpart (runThrough tubeFormLinks sixTickList (onlyAt ⟨1, 1, 0⟩ v) ⟨1, 1, 0⟩) = F11 *ᵥ cpart v := by
  simp only [APFOne.Mirror.sixTickList, APFOne.Mirror.runThrough, tickThrough, tubeFormLinks,
    APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt,
    V3.mk.injEq]
  norm_num
  simp only [APFOne.TubeForm.fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    APFOne.TubeForm.iPow_neg_one, APFOne.TubeForm.iPow_neg_two, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay]
  ext i
  fin_cases i <;> simp [cpart, F11, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)

theorem the_partway_word_at_the_class_place_11 (v : Num4) :
    cpart (runThrough tubeFormLinks (partwayAt ⟨1, 1, 0⟩) (onlyAt ⟨1, 1, 0⟩ v) ⟨1, 1, 0⟩) = P11 *ᵥ cpart v := by
  simp only [partwayAt, APFOne.Mirror.runThrough, tickThrough, tubeFormLinks,
    APFOne.AtAPlace.ahead_zero_eq, APFOne.AtAPlace.ahead_one_eq, APFOne.AtAPlace.ahead_two_eq,
    APFOne.AtAPlace.behind_zero_eq, APFOne.AtAPlace.behind_one_eq, APFOne.AtAPlace.behind_two_eq, onlyAt,
    V3.mk.injEq, APFOne.AtAPlace.makeAt, vadd]
  norm_num
  simp only [APFOne.TubeForm.fin_two_ne_one, if_false, neg_zero, iPow_zero, APFOne.Mirror.iPow_one_eq,
    APFOne.TubeForm.iPow_neg_one, iTurn_apply, trueFrom, APFPaper6.MarkWorld.relay,
    APFPaper6.MarkWorld.partOn]
  ext i
  fin_cases i <;> simp [cpart, P11, mulVec, dotProduct, Fin.sum_univ_two, Complex.ext_iff] <;>
    first | ring1 | (constructor <;> ring1)


theorem cpart_iTurn (q : Num4) : cpart (iTurn q) = I • cpart q := by
  rw [iTurn_apply]
  ext i
  fin_cases i <;> simp [cpart, Complex.ext_iff]

theorem cpart_iPow (n : ZMod 4) (q : Num4) : cpart (iPow n q) = I ^ n.val • cpart q := by
  show cpart (iTurn^[n.val] q) = _
  induction n.val with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', cpart_iTurn, ih, smul_smul, pow_succ, mul_comm]

theorem I_pow_val_add_val_neg (n : ZMod 4) : I ^ (n.val + (-n).val) = 1 := by
  have h4 : (n.val + (-n).val) % 4 = 0 := by rw [← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
  rw [← Nat.div_add_mod (n.val + (-n).val) 4, h4, add_zero, pow_mul, Complex.I_pow_four, one_pow]

theorem a_word_moved_by_an_even_step_acts_at_the_moved_place_by_the_same_matrix (l : List OneStep) (c a : V3)
    (hx : a.x % 2 = 0) (hy : a.y % 2 = 0) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ v, cpart (runThrough tubeFormLinks l (onlyAt c v) c) = M *ᵥ cpart v) (v : Num4) :
    cpart (runThrough tubeFormLinks (moveWord a l) (onlyAt (vadd c a) v) (vadd c a)) = M *ᵥ cpart v := by
  obtain ⟨g, hg⟩ := (APFOne.Quarter.two_ways_of_linking_are_one_turn_apart_exactly_when_their_loop_counts_agree
    (pullLinks a tubeFormLinks) tubeFormLinks).2
    (the_tube_form_read_from_places_moved_by_an_even_step_has_the_tube_forms_loop_counts a hx hy)
  have e : onlyAt c v = turnAtEach g (onlyAt c (iPow (-g c) v)) := by
    rw [← onlyAt_turned, ← iPow_add, add_neg_cancel, iPow_zero]
  rw [onlyAt_move, runThrough_move, ← hg, e, runThrough_turned]
  simp only [moveField, vsub_vadd, turnAtEach]
  rw [cpart_iPow, h, cpart_iPow, mulVec_smul, smul_smul, ← pow_add, I_pow_val_add_val_neg, one_smul]

theorem byClass_classOf {α : Type} (a b c d : α) (p : V3) : byClass a b c d (classOf p) = byClass a b c d p := by
  have ex : p.x % 2 % 2 = p.x % 2 := by omega
  have ey : p.y % 2 % 2 = p.y % 2 := by omega
  simp only [byClass, classOf, ex, ey]

theorem six_ticks_at_a_places_class (p : V3) (v : Num4) :
    cpart (runThrough tubeFormLinks sixTickList (onlyAt (classOf p) v) (classOf p)) = sixMat p *ᵥ cpart v := by
  rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy
  · rw [show classOf p = ⟨0, 0, 0⟩ by simp [classOf, hx, hy], show sixMat p = F00 by simp [sixMat, byClass, hx, hy]]
    exact six_ticks_at_the_class_place_00 v
  · rw [show classOf p = ⟨0, 1, 0⟩ by simp [classOf, hx, hy], show sixMat p = F01 by simp [sixMat, byClass, hx, hy]]
    exact six_ticks_at_the_class_place_01 v
  · rw [show classOf p = ⟨1, 0, 0⟩ by simp [classOf, hx, hy], show sixMat p = F10 by simp [sixMat, byClass, hx, hy]]
    exact six_ticks_at_the_class_place_10 v
  · rw [show classOf p = ⟨1, 1, 0⟩ by simp [classOf, hx, hy], show sixMat p = F11 by simp [sixMat, byClass, hx, hy]]
    exact six_ticks_at_the_class_place_11 v

theorem partway_at_a_places_class (p : V3) (v : Num4) :
    cpart (runThrough tubeFormLinks (partwayAt (classOf p)) (onlyAt (classOf p) v) (classOf p)) =
      partMat p *ᵥ cpart v := by
  rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy
  · rw [show classOf p = ⟨0, 0, 0⟩ by simp [classOf, hx, hy], show partMat p = P00 by simp [partMat, byClass, hx, hy]]
    exact the_partway_word_at_the_class_place_00 v
  · rw [show classOf p = ⟨0, 1, 0⟩ by simp [classOf, hx, hy], show partMat p = P01 by simp [partMat, byClass, hx, hy]]
    exact the_partway_word_at_the_class_place_01 v
  · rw [show classOf p = ⟨1, 0, 0⟩ by simp [classOf, hx, hy], show partMat p = P10 by simp [partMat, byClass, hx, hy]]
    exact the_partway_word_at_the_class_place_10 v
  · rw [show classOf p = ⟨1, 1, 0⟩ by simp [classOf, hx, hy], show partMat p = P11 by simp [partMat, byClass, hx, hy]]
    exact the_partway_word_at_the_class_place_11 v

theorem moveWord_partwayAt (c a : V3) : moveWord a (partwayAt c) = partwayAt (vadd c a) := by
  simp only [partwayAt, moveWord, moveStep, List.map_cons, List.map_nil, List.cons.injEq, and_true, true_and]
  congr 1
  ext <;> simp only [vadd] <;> ring

theorem at_every_place_under_the_tube_form_each_context_of_one_way_acts_by_its_matrix (p : V3) (c : Fin 4)
    (v : Num4) :
    cpart (runThrough tubeFormLinks (wordsAt p c) (onlyAt p v) p) = ctxMatAt p c *ᵥ cpart v := by
  set a := vsub p (classOf p) with ha
  have hx : a.x % 2 = 0 := by simp only [ha, vsub, classOf]; omega
  have hy : a.y % 2 = 0 := by simp only [ha, vsub, classOf]; omega
  have hp : vadd (classOf p) a = p := by rw [ha, vadd_vsub_self]
  fin_cases c
  · simp [wordsAt, ctxMatAt, runThrough, onlyAt]
  · simp [wordsAt, ctxMatAt, runThrough, onlyAt]
  · show cpart (runThrough tubeFormLinks sixTickList (onlyAt p v) p) = sixMat p *ᵥ cpart v
    have h := a_word_moved_by_an_even_step_acts_at_the_moved_place_by_the_same_matrix sixTickList (classOf p) a hx hy
      (sixMat p) (six_ticks_at_a_places_class p) v
    rw [moveWord_sixTickList, hp] at h
    exact h
  · show cpart (runThrough tubeFormLinks (partwayAt p) (onlyAt p v) p) = partMat p *ᵥ cpart v
    have h := a_word_moved_by_an_even_step_acts_at_the_moved_place_by_the_same_matrix (partwayAt (classOf p))
      (classOf p) a hx hy (partMat p) (partway_at_a_places_class p) v
    rw [moveWord_partwayAt, hp] at h
    exact h

theorem runThrough_nought (L : APFOne.Quarter.LinksQ) (l : List OneStep) :
    runThrough L l (fun _ => (⟨0, 0, 0, 0⟩ : Num4)) = fun _ => ⟨0, 0, 0, 0⟩ := by
  induction l with
  | nil => rfl
  | cons st l ih =>
    cases st with
    | tick k => simp only [runThrough, APFOne.WithTheLink.tickThrough_nought, ih]
    | make q s => simp only [runThrough, APFOne.WithTheLink.makeAt_nought, ih]
    | knock =>
      have e : (fun _ : V3 => iTurn (⟨0, 0, 0, 0⟩ : Num4)) = fun _ => ⟨0, 0, 0, 0⟩ := by
        funext _; rw [iTurn_apply]; simp
      simp only [runThrough, e, ih]

theorem columns_of_runFirst (L : APFOne.Quarter.LinksQ) (l : List OneStep) :
    ∀ (Ψ : APFPaper6.TwoWaysGrid.JField) (q : V3),
      (fun p => (APFPaper6.TwoWaysGrid.swapJ (runFirst L l Ψ p q)).1) =
          runThrough L l (fun p => (APFPaper6.TwoWaysGrid.swapJ (Ψ p q)).1) ∧
        (fun p => (APFPaper6.TwoWaysGrid.swapJ (runFirst L l Ψ p q)).2) =
          runThrough L l (fun p => (APFPaper6.TwoWaysGrid.swapJ (Ψ p q)).2) := by
  induction l with
  | nil => intro Ψ q; exact ⟨rfl, rfl⟩
  | cons st l ih =>
    intro Ψ q
    cases st with
    | tick k =>
      simp only [runFirst, runThrough]
      rw [(ih _ q).1, (ih _ q).2, APFOne.WithTheLink.col1_tickFirstThrough, APFOne.WithTheLink.col2_tickFirstThrough]
      exact ⟨rfl, rfl⟩
    | make r s =>
      simp only [runFirst, runThrough]
      rw [(ih _ q).1, (ih _ q).2, (APFOne.AtAPlace.column_of_madeFirstF r s Ψ q).1,
        (APFOne.AtAPlace.column_of_madeFirstF r s Ψ q).2]
      exact ⟨rfl, rfl⟩
    | knock =>
      simp only [runFirst, runThrough]
      rw [(ih _ q).1, (ih _ q).2]
      constructor <;> congr 1

theorem columns_of_runSecond (L : APFOne.Quarter.LinksQ) (l : List OneStep) :
    ∀ (Ψ : APFPaper6.TwoWaysGrid.JField) (p : V3),
      (fun q => (runSecond L l Ψ p q).1) = runThrough L l (fun q => (Ψ p q).1) ∧
        (fun q => (runSecond L l Ψ p q).2) = runThrough L l (fun q => (Ψ p q).2) := by
  induction l with
  | nil => intro Ψ p; exact ⟨rfl, rfl⟩
  | cons st l ih =>
    intro Ψ p
    cases st with
    | tick k =>
      simp only [runSecond, runThrough]
      rw [(ih _ p).1, (ih _ p).2]
      exact ⟨rfl, rfl⟩
    | make r s =>
      simp only [runSecond, runThrough]
      rw [(ih _ p).1, (ih _ p).2]
      constructor <;> congr 1 <;> funext q <;> by_cases h : q = r <;>
        simp [APFPaper6.TwoWaysGrid.madeSecondF, APFOne.AtAPlace.makeAt, onlyAt, h, APFPaper6.TwoWays.gainSecond,
          APFPaper6.TwoWaysGrid.zeroJ]
    | knock =>
      simp only [runSecond, runThrough]
      rw [(ih _ p).1, (ih _ p).2]
      exact ⟨rfl, rfl⟩

theorem swapJ_eq_zeroJ (X : APFPaper6.TwoWays.Joint2) (h1 : (APFPaper6.TwoWaysGrid.swapJ X).1 = ⟨0, 0, 0, 0⟩)
    (h2 : (APFPaper6.TwoWaysGrid.swapJ X).2 = ⟨0, 0, 0, 0⟩) : X = APFPaper6.TwoWaysGrid.zeroJ := by
  rw [← swapJ_swapJ X, show APFPaper6.TwoWaysGrid.swapJ X = (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩) from Prod.ext h1 h2]
  rfl

theorem the_first_ways_word_from_both_ways_at_a_place (L : APFOne.Quarter.LinksQ) (l : List OneStep) (p : V3)
    (J : APFPaper6.TwoWays.Joint2) (q : V3) :
    runFirst L l (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p q =
      if q = p then APFPaper6.TwoWaysGrid.swapJ (runThrough L l (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).1) p,
        runThrough L l (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).2) p)
      else APFPaper6.TwoWaysGrid.zeroJ := by
  obtain ⟨h1, h2⟩ := columns_of_runFirst L l (APFPaper6.TwoWaysGrid.onlyAtJ p p J) q
  by_cases hq : q = p
  · subst hq
    have c1 : (fun r => (APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.onlyAtJ q q J r q)).1) =
        onlyAt q (APFPaper6.TwoWaysGrid.swapJ J).1 := by
      funext r; by_cases h : r = q <;> simp [APFPaper6.TwoWaysGrid.onlyAtJ, onlyAt, h, APFPaper6.TwoWaysGrid.swapJ,
        APFPaper6.TwoWaysGrid.zeroJ]
    have c2 : (fun r => (APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.onlyAtJ q q J r q)).2) =
        onlyAt q (APFPaper6.TwoWaysGrid.swapJ J).2 := by
      funext r; by_cases h : r = q <;> simp [APFPaper6.TwoWaysGrid.onlyAtJ, onlyAt, h, APFPaper6.TwoWaysGrid.swapJ,
        APFPaper6.TwoWaysGrid.zeroJ]
    rw [c1] at h1; rw [c2] at h2
    rw [if_pos rfl, ← h1, ← h2, Prod.mk.eta, swapJ_swapJ]
  · rw [if_neg hq]
    have c0 : ∀ i : Bool, (fun r => (if i then (APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.onlyAtJ p p J r q)).1
        else (APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.onlyAtJ p p J r q)).2)) = fun _ => ⟨0, 0, 0, 0⟩ := by
      intro i; funext r; cases i <;> simp [APFPaper6.TwoWaysGrid.onlyAtJ, hq, APFPaper6.TwoWaysGrid.swapJ,
        APFPaper6.TwoWaysGrid.zeroJ]
    have z1 := c0 true; have z2 := c0 false
    simp only [if_true, Bool.false_eq_true, if_false] at z1 z2
    rw [z1, runThrough_nought] at h1; rw [z2, runThrough_nought] at h2
    exact swapJ_eq_zeroJ _ (congrFun h1 p) (congrFun h2 p)

theorem both_ways_words_from_both_ways_at_a_place (L : APFOne.Quarter.LinksQ) (l l' : List OneStep) (p : V3)
    (J : APFPaper6.TwoWays.Joint2) :
    runSecond L l' (runFirst L l (APFPaper6.TwoWaysGrid.onlyAtJ p p J)) p p =
      (runThrough L l' (onlyAt p (APFPaper6.TwoWaysGrid.swapJ (runThrough L l (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).1) p,
          runThrough L l (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).2) p)).1) p,
        runThrough L l' (onlyAt p (APFPaper6.TwoWaysGrid.swapJ (runThrough L l (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).1) p,
          runThrough L l (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).2) p)).2) p) := by
  obtain ⟨h1, h2⟩ := columns_of_runSecond L l' (runFirst L l (APFPaper6.TwoWaysGrid.onlyAtJ p p J)) p
  have e1 : (fun q => (runFirst L l (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p q).1) =
      onlyAt p (APFPaper6.TwoWaysGrid.swapJ (runThrough L l (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).1) p,
        runThrough L l (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).2) p)).1 := by
    funext q; rw [the_first_ways_word_from_both_ways_at_a_place]; by_cases hq : q = p <;>
      simp [onlyAt, hq, APFPaper6.TwoWaysGrid.zeroJ]
  have e2 : (fun q => (runFirst L l (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p q).2) =
      onlyAt p (APFPaper6.TwoWaysGrid.swapJ (runThrough L l (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).1) p,
        runThrough L l (onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).2) p)).2 := by
    funext q; rw [the_first_ways_word_from_both_ways_at_a_place]; by_cases hq : q = p <;>
      simp [onlyAt, hq, APFPaper6.TwoWaysGrid.zeroJ]
  rw [e1] at h1; rw [e2] at h2
  exact Prod.ext (congrFun h1 p) (congrFun h2 p)

theorem under_the_tube_form_the_joints_weight_at_every_place_is_a_corner_after_the_two_ways_matrices (p : V3)
    (c d : Fin 4) (J : APFPaper6.TwoWays.Joint2) :
    jointWeightAt tubeFormLinks p c d J = Complex.normSq (cornerOf (ctxMatAt p) (ctxSideAt p) (toC J) c d) := by
  unfold jointWeightAt cornerOf
  rw [both_ways_words_from_both_ways_at_a_place,
    APFOne.WithTheLink.toC_second_of (fun v => runThrough tubeFormLinks (wordsAt p d) (onlyAt p v) p) (ctxMatAt p d)
      (at_every_place_under_the_tube_form_each_context_of_one_way_acts_by_its_matrix p d),
    APFOne.WithTheLink.toC_first_of (fun v => runThrough tubeFormLinks (wordsAt p c) (onlyAt p v) p) (ctxMatAt p c)
      (at_every_place_under_the_tube_form_each_context_of_one_way_acts_by_its_matrix p c), Matrix.mulVec_mulVec]

theorem row_0_at_every_place (p : V3) : ∀ m, ctxMatAt p 0 (ix (ctxSideAt p 0)) m =
    1 * APFOne.WithTheLink.ctxMat 0 (ix (APFOne.WithTheLink.ctxSide 0)) m := by
  intro m
  fin_cases m <;> simp [ctxMatAt, ctxSideAt, ix, APFOne.WithTheLink.ctxMat, APFOne.WithTheLink.ctxSide]

theorem row_1_at_every_place (p : V3) : ∀ m, ctxMatAt p 1 (ix (ctxSideAt p 1)) m =
    1 * APFOne.WithTheLink.ctxMat 1 (ix (APFOne.WithTheLink.ctxSide 1)) m := by
  intro m
  fin_cases m <;> simp [ctxMatAt, ctxSideAt, ix, APFOne.WithTheLink.ctxMat, APFOne.WithTheLink.ctxSide]

theorem row_2_at_the_class_00 (p : V3) (hx : p.x % 2 = 0) (hy : p.y % 2 = 0) :
    ∀ m, ctxMatAt p 2 (ix (ctxSideAt p 2)) m =
      (I) * APFOne.WithTheLink.ctxMat 2 (ix (APFOne.WithTheLink.ctxSide 2)) m := by
  intro m
  fin_cases m <;> simp [ctxMatAt, ctxSideAt, ix, APFOne.WithTheLink.ctxMat,
    APFOne.WithTheLink.ctxSide, sixMat, partMat, byClass, hx, hy, F00, P00,
    APFOne.WithTheLink.Fmat, APFOne.WithTheLink.Pmat, Complex.ext_iff]

theorem row_2_at_the_class_10 (p : V3) (hx : p.x % 2 = 1) (hy : p.y % 2 = 0) :
    ∀ m, ctxMatAt p 2 (ix (ctxSideAt p 2)) m =
      (1) * APFOne.WithTheLink.ctxMat 2 (ix (APFOne.WithTheLink.ctxSide 2)) m := by
  intro m
  fin_cases m <;> simp [ctxMatAt, ctxSideAt, ix, APFOne.WithTheLink.ctxMat,
    APFOne.WithTheLink.ctxSide, sixMat, partMat, byClass, hx, hy, F10, P10,
    APFOne.WithTheLink.Fmat, APFOne.WithTheLink.Pmat]

theorem row_2_at_the_class_01 (p : V3) (hx : p.x % 2 = 0) (hy : p.y % 2 = 1) :
    ∀ m, ctxMatAt p 2 (ix (ctxSideAt p 2)) m =
      (-1) * APFOne.WithTheLink.ctxMat 2 (ix (APFOne.WithTheLink.ctxSide 2)) m := by
  intro m
  fin_cases m <;> simp [ctxMatAt, ctxSideAt, ix, APFOne.WithTheLink.ctxMat,
    APFOne.WithTheLink.ctxSide, sixMat, partMat, byClass, hx, hy, F01, P01,
    APFOne.WithTheLink.Fmat, APFOne.WithTheLink.Pmat, Complex.ext_iff]

theorem row_2_at_the_class_11 (p : V3) (hx : p.x % 2 = 1) (hy : p.y % 2 = 1) :
    ∀ m, ctxMatAt p 2 (ix (ctxSideAt p 2)) m =
      (-I) * APFOne.WithTheLink.ctxMat 2 (ix (APFOne.WithTheLink.ctxSide 2)) m := by
  intro m
  fin_cases m <;> simp [ctxMatAt, ctxSideAt, ix, APFOne.WithTheLink.ctxMat,
    APFOne.WithTheLink.ctxSide, sixMat, partMat, byClass, hx, hy, F11, P11,
    APFOne.WithTheLink.Fmat, APFOne.WithTheLink.Pmat, Complex.ext_iff]

theorem row_3_at_the_class_00 (p : V3) (hx : p.x % 2 = 0) (hy : p.y % 2 = 0) :
    ∀ m, ctxMatAt p 3 (ix (ctxSideAt p 3)) m =
      (-I) * APFOne.WithTheLink.ctxMat 3 (ix (APFOne.WithTheLink.ctxSide 3)) m := by
  intro m
  fin_cases m <;> simp [ctxMatAt, ctxSideAt, ix, APFOne.WithTheLink.ctxMat,
    APFOne.WithTheLink.ctxSide, sixMat, partMat, byClass, hx, hy, F00, P00,
    APFOne.WithTheLink.Fmat, APFOne.WithTheLink.Pmat, Complex.ext_iff]

theorem row_3_at_the_class_10 (p : V3) (hx : p.x % 2 = 1) (hy : p.y % 2 = 0) :
    ∀ m, ctxMatAt p 3 (ix (ctxSideAt p 3)) m =
      (1) * APFOne.WithTheLink.ctxMat 3 (ix (APFOne.WithTheLink.ctxSide 3)) m := by
  intro m
  fin_cases m <;> simp [ctxMatAt, ctxSideAt, ix, APFOne.WithTheLink.ctxMat,
    APFOne.WithTheLink.ctxSide, sixMat, partMat, byClass, hx, hy, F10, P10,
    APFOne.WithTheLink.Fmat, APFOne.WithTheLink.Pmat]

theorem row_3_at_the_class_01 (p : V3) (hx : p.x % 2 = 0) (hy : p.y % 2 = 1) :
    ∀ m, ctxMatAt p 3 (ix (ctxSideAt p 3)) m =
      (-I) * APFOne.WithTheLink.ctxMat 3 (ix (APFOne.WithTheLink.ctxSide 3)) m := by
  intro m
  fin_cases m <;> simp [ctxMatAt, ctxSideAt, ix, APFOne.WithTheLink.ctxMat,
    APFOne.WithTheLink.ctxSide, sixMat, partMat, byClass, hx, hy, F01, P01,
    APFOne.WithTheLink.Fmat, APFOne.WithTheLink.Pmat, Complex.ext_iff]

theorem row_3_at_the_class_11 (p : V3) (hx : p.x % 2 = 1) (hy : p.y % 2 = 1) :
    ∀ m, ctxMatAt p 3 (ix (ctxSideAt p 3)) m =
      (-I) * APFOne.WithTheLink.ctxMat 3 (ix (APFOne.WithTheLink.ctxSide 3)) m := by
  intro m
  fin_cases m <;> simp [ctxMatAt, ctxSideAt, ix, APFOne.WithTheLink.ctxMat,
    APFOne.WithTheLink.ctxSide, sixMat, partMat, byClass, hx, hy, F11, P11,
    APFOne.WithTheLink.Fmat, APFOne.WithTheLink.Pmat, Complex.ext_iff]

theorem under_the_tube_form_the_row_each_context_reads_at_every_place_is_the_single_links_turned (p : V3)
    (c : Fin 4) :
    ∃ ω : ℂ, Complex.normSq ω = 1 ∧ ∀ m, ctxMatAt p c (ix (ctxSideAt p c)) m =
      ω * APFOne.WithTheLink.ctxMat c (ix (APFOne.WithTheLink.ctxSide c)) m := by
  rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy <;>
    fin_cases c
  · exact ⟨1, by simp, row_0_at_every_place p⟩
  · exact ⟨1, by simp, row_1_at_every_place p⟩
  · exact ⟨I, by simp, row_2_at_the_class_00 p hx hy⟩
  · exact ⟨-I, by simp, row_3_at_the_class_00 p hx hy⟩
  · exact ⟨1, by simp, row_0_at_every_place p⟩
  · exact ⟨1, by simp, row_1_at_every_place p⟩
  · exact ⟨-1, by simp, row_2_at_the_class_01 p hx hy⟩
  · exact ⟨-I, by simp, row_3_at_the_class_01 p hx hy⟩
  · exact ⟨1, by simp, row_0_at_every_place p⟩
  · exact ⟨1, by simp, row_1_at_every_place p⟩
  · exact ⟨1, by simp, row_2_at_the_class_10 p hx hy⟩
  · exact ⟨1, by simp, row_3_at_the_class_10 p hx hy⟩
  · exact ⟨1, by simp, row_0_at_every_place p⟩
  · exact ⟨1, by simp, row_1_at_every_place p⟩
  · exact ⟨-I, by simp, row_2_at_the_class_11 p hx hy⟩
  · exact ⟨-I, by simp, row_3_at_the_class_11 p hx hy⟩

theorem cornerOf_eq (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (side : Fin 4 → Bool) (x : Ix → ℂ) (c d : Fin 4) :
    cornerOf A side x c d = ∑ i, A c (ix (side c)) i * ∑ j, A d (ix (side d)) j * x (i, j) := by
  unfold cornerOf
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [APFOne.WithTheLink.the_two_ways_matrices_together]
  ring

theorem under_the_tube_form_at_every_place_the_sixteen_joint_weights_are_those_of_the_single_link_at_the_origin
    (p : V3) (c d : Fin 4) (J : APFPaper6.TwoWays.Joint2) :
    jointWeightAt tubeFormLinks p c d J = APFOne.WithTheLink.jointRecordWeight (APFOne.Quarter.witnessLinks 1) c d J := by
  obtain ⟨ωc, hωc, hc⟩ := under_the_tube_form_the_row_each_context_reads_at_every_place_is_the_single_links_turned p c
  obtain ⟨ωd, hωd, hd⟩ := under_the_tube_form_the_row_each_context_reads_at_every_place_is_the_single_links_turned p d
  rw [under_the_tube_form_the_joints_weight_at_every_place_is_a_corner_after_the_two_ways_matrices,
    APFOne.WithTheLink.the_joints_record_weight_is_a_corner_after_the_two_words_matrices, cornerOf_eq,
    APFOne.WithTheLink.cornerVal_eq]
  have e : ∑ i, ctxMatAt p c (ix (ctxSideAt p c)) i * ∑ j, ctxMatAt p d (ix (ctxSideAt p d)) j * toC J (i, j) =
      (ωc * ωd) * ∑ i, APFOne.WithTheLink.ctxMat c (ix (APFOne.WithTheLink.ctxSide c)) i *
        ∑ j, APFOne.WithTheLink.ctxMat d (ix (APFOne.WithTheLink.ctxSide d)) j * toC J (i, j) := by
    simp only [hc, hd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e, Complex.normSq_mul, Complex.normSq_mul, hωc, hωd, one_mul, one_mul]

theorem weight_partOn (s : Bool) (w : Num4) : (weight (APFPaper6.MarkWorld.partOn s w) : ℝ) =
    Complex.normSq (cpart w (ix s)) := by
  cases s <;> simp [APFPaper6.MarkWorld.partOn, weight, cpart, ix, Complex.normSq_apply] <;> ring

theorem fourWeights_eq (v : Num4) (c : Fin 4) : APFOne.Mirror.fourWeights v c =
    weight (APFPaper6.MarkWorld.partOn (APFOne.WithTheLink.ctxSide c)
      (APFOne.WithTheLink.oneWordThrough (APFOne.Quarter.witnessLinks 1) c (onlyAt ⟨0, 0, 0⟩ v) ⟨0, 0, 0⟩)) := by
  fin_cases c <;> simp [APFOne.Mirror.fourWeights, APFOne.WithTheLink.ctxSide, APFOne.WithTheLink.oneWordThrough,
    onlyAt]

theorem under_the_tube_form_at_every_place_one_ways_four_weights_are_those_of_the_single_link_at_the_origin
    (p : V3) (c : Fin 4) (v : Num4) : oneWeightAt tubeFormLinks p c v = APFOne.Mirror.fourWeights v c := by
  obtain ⟨ω, hω, hc⟩ := under_the_tube_form_the_row_each_context_reads_at_every_place_is_the_single_links_turned p c
  have key : (oneWeightAt tubeFormLinks p c v : ℝ) = (APFOne.Mirror.fourWeights v c : ℝ) := by
    rw [oneWeightAt, weight_partOn, at_every_place_under_the_tube_form_each_context_of_one_way_acts_by_its_matrix,
      fourWeights_eq, APFOne.WithTheLink.oneWordThrough_at_the_origin, weight_partOn,
      APFOne.WithTheLink.cpart_oneAt]
    simp only [Matrix.mulVec, dotProduct, hc]
    rw [show ∑ m, ω * APFOne.WithTheLink.ctxMat c (ix (APFOne.WithTheLink.ctxSide c)) m * cpart v m =
        ω * ∑ m, APFOne.WithTheLink.ctxMat c (ix (APFOne.WithTheLink.ctxSide c)) m * cpart v m by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring]
    rw [Complex.normSq_mul, hω, one_mul]
  exact_mod_cast key

theorem under_the_tube_form_at_every_place_four_record_weights_tell_numbers_apart_exactly_up_to_a_complex_multiple
    (p : V3) (v v' : Num4) (hv : weight v ≠ 0) (hv' : weight v' ≠ 0)
    (h : ∀ i, oneWeightAt tubeFormLinks p i v * weight v' = oneWeightAt tubeFormLinks p i v' * weight v) :
    ∃ κ : ℂ, cpart v' = κ • cpart v := by
  simp only [under_the_tube_form_at_every_place_one_ways_four_weights_are_those_of_the_single_link_at_the_origin] at h
  exact APFOne.Mirror.with_one_link_of_count_one_four_record_weights_tell_numbers_apart_exactly_up_to_a_complex_multiple
    v v' hv hv' h

theorem under_the_tube_form_at_every_place_the_worlds_sixteen_record_weights_tell_held_joints_apart_exactly_up_to_a_complex_multiple
    (p : V3) (J J' : APFPaper6.TwoWays.Joint2) (hJ : toC J ≠ 0) (hJ' : toC J' ≠ 0) :
    (∀ c d, jointWeightAt tubeFormLinks p c d J * (jointWeightAt tubeFormLinks p 0 0 J' + jointWeightAt tubeFormLinks p 0 1 J' + jointWeightAt tubeFormLinks p 1 0 J' + jointWeightAt tubeFormLinks p 1 1 J') =
        jointWeightAt tubeFormLinks p c d J' * (jointWeightAt tubeFormLinks p 0 0 J + jointWeightAt tubeFormLinks p 0 1 J + jointWeightAt tubeFormLinks p 1 0 J + jointWeightAt tubeFormLinks p 1 1 J)) ↔
      ∃ κ : ℂ, toC J' = κ • toC J := by
  simp only [under_the_tube_form_at_every_place_the_sixteen_joint_weights_are_those_of_the_single_link_at_the_origin]
  exact APFOne.WithTheLink.with_one_link_of_count_one_the_worlds_sixteen_record_weights_tell_held_joints_apart_exactly_up_to_a_complex_multiple
    J J' hJ hJ'

theorem side_P_side_one (P : Matrix (Fin 2) (Fin 2) ℂ) : sideM true * P * sideM false = P 0 1 • single 0 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sideM, ix, Matrix.mul_apply, single]

theorem side_P_side_ten (P : Matrix (Fin 2) (Fin 2) ℂ) : sideM false * P * sideM true = P 1 0 • single 1 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sideM, ix, Matrix.mul_apply, single]

theorem the_partway_words_cross_entries_are_not_nought_at_every_place (p : V3) :
    partMat p 0 1 ≠ 0 ∧ partMat p 1 0 ≠ 0 := by
  rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy <;>
    simp [partMat, byClass, hx, hy, P00, P10, P01, P11]

theorem quarter_memT (p : V3) : quarterM ∈ Algebra.adjoin ℝ (atAPlaceTube p) :=
  Algebra.subset_adjoin (Or.inr (Or.inr (Or.inl rfl)))

theorem complex_smul_memT (p : V3) (c : ℂ) {M : Matrix Ix Ix ℂ} (hM : M ∈ Algebra.adjoin ℝ (atAPlaceTube p)) :
    c • M ∈ Algebra.adjoin ℝ (atAPlaceTube p) := by
  have e : c • M = c.re • M + c.im • (quarterM * M) := by
    ext i j
    simp [quarterM, Complex.ext_iff]
    ring
  rw [e]
  exact Subalgebra.add_mem _ (Subalgebra.smul_mem _ hM _)
    (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (quarter_memT p) hM) _)

theorem firstP_memT (p : V3) : firstM (partMat p) ∈ Algebra.adjoin ℝ (atAPlaceTube p) := by
  have e : firstM (partMat p) = makingM true true * firstM (partMat p) + makingM true false * firstM (partMat p) := by
    rw [← add_mul, a_ways_two_makings_add_to_the_identity true, one_mul]
  rw [e]
  exact Subalgebra.add_mem _
    (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨true, rfl⟩)))))))
    (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, rfl⟩)))))))

theorem secondP_memT (p : V3) : secondM (partMat p) ∈ Algebra.adjoin ℝ (atAPlaceTube p) := by
  have e : secondM (partMat p) =
      makingM false true * secondM (partMat p) + makingM false false * secondM (partMat p) := by
    rw [← add_mul, a_ways_two_makings_add_to_the_identity false, one_mul]
  rw [e]
  exact Subalgebra.add_mem _
    (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨true, rfl⟩)))))))
    (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨false, rfl⟩)))))))

theorem first_unit_memT (p : V3) (a c : Fin 2) : firstM (single a c 1) ∈ Algebra.adjoin ℝ (atAPlaceTube p) := by
  have hP : ∀ s, firstM (sideM s) ∈ Algebra.adjoin ℝ (atAPlaceTube p) :=
    fun s => Algebra.subset_adjoin (Or.inl ⟨true, s, rfl⟩)
  obtain ⟨h01, h10⟩ := the_partway_words_cross_entries_are_not_nought_at_every_place p
  fin_cases a <;> fin_cases c
  · exact hP true
  · have e : firstM (single 0 1 1) =
        (partMat p 0 1)⁻¹ • (firstM (sideM true) * firstM (partMat p) * firstM (sideM false)) := by
      rw [← firstM_mul, ← firstM_mul, side_P_side_one, ← firstM_smul, smul_smul, inv_mul_cancel₀ h01, one_smul]
    rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, e]
    exact complex_smul_memT p _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hP true) (firstP_memT p)) (hP false))
  · have e : firstM (single 1 0 1) =
        (partMat p 1 0)⁻¹ • (firstM (sideM false) * firstM (partMat p) * firstM (sideM true)) := by
      rw [← firstM_mul, ← firstM_mul, side_P_side_ten, ← firstM_smul, smul_smul, inv_mul_cancel₀ h10, one_smul]
    rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, e]
    exact complex_smul_memT p _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hP false) (firstP_memT p)) (hP true))
  · exact hP false

theorem second_unit_memT (p : V3) (b d : Fin 2) : secondM (single b d 1) ∈ Algebra.adjoin ℝ (atAPlaceTube p) := by
  have hP : ∀ s, secondM (sideM s) ∈ Algebra.adjoin ℝ (atAPlaceTube p) :=
    fun s => Algebra.subset_adjoin (Or.inl ⟨false, s, rfl⟩)
  obtain ⟨h01, h10⟩ := the_partway_words_cross_entries_are_not_nought_at_every_place p
  fin_cases b <;> fin_cases d
  · exact hP true
  · have e : secondM (single 0 1 1) =
        (partMat p 0 1)⁻¹ • (secondM (sideM true) * secondM (partMat p) * secondM (sideM false)) := by
      rw [← secondM_mul, ← secondM_mul, side_P_side_one, ← secondM_smul, smul_smul, inv_mul_cancel₀ h01, one_smul]
    rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, e]
    exact complex_smul_memT p _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hP true) (secondP_memT p)) (hP false))
  · have e : secondM (single 1 0 1) =
        (partMat p 1 0)⁻¹ • (secondM (sideM false) * secondM (partMat p) * secondM (sideM true)) := by
      rw [← secondM_mul, ← secondM_mul, side_P_side_ten, ← secondM_smul, smul_smul, inv_mul_cancel₀ h10, one_smul]
    rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, e]
    exact complex_smul_memT p _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hP false) (secondP_memT p)) (hP true))
  · exact hP false

theorem under_the_tube_form_at_every_place_the_one_worlds_actions_there_generate_every_complex_map_of_the_joint
    (p : V3) : Algebra.adjoin ℝ (atAPlaceTube p) = ⊤ := by
  refine eq_top_iff.2 fun M _ => ?_
  rw [Matrix.matrix_eq_sum_single M]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun j _ => ?_
  rw [show single i j (M i j) = M i j • single i j (1 : ℂ) by rw [smul_single, smul_eq_mul, mul_one]]
  refine complex_smul_memT p _ ?_
  rw [unit_eq]
  exact Subalgebra.mul_mem _ (first_unit_memT p _ _) (second_unit_memT p _ _)

theorem under_the_tube_form_at_every_place_what_commutes_with_every_action_there_is_a_plus_b_times_the_quarter_turn
    (p : V3) (M : Matrix Ix Ix ℂ) (hM : ∀ N ∈ atAPlaceTube p, Commute N M) :
    ∃ a b : ℝ, M = a • 1 + b • quarterM := by
  have hall : ∀ N ∈ Algebra.adjoin ℝ (atAPlaceTube p), Commute N M := by
    intro N hN
    exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hN (fun x hx => (hM x hx).symm)).symm
  refine what_commutes_with_every_fragment_is_a_complex_multiple_of_the_identity M (fun N _ => hall N ?_)
  rw [under_the_tube_form_at_every_place_the_one_worlds_actions_there_generate_every_complex_map_of_the_joint]
  trivial

theorem the_effect_a_context_reads (A : Matrix (Fin 2) (Fin 2) ℂ) (s : Bool) (m n : Fin 2) :
    (Aᴴ * sideM s * A) m n = (starRingEnd ℂ) (A (ix s) m) * A (ix s) n := by
  simp only [Matrix.mul_apply, sideM, Matrix.conjTranspose_apply, single, Matrix.of_apply]
  cases s <;> simp [ix, Fin.sum_univ_two]

theorem under_the_tube_form_every_place_reads_the_single_links_four_effects (p : V3) (c : Fin 4) :
    (ctxMatAt p c)ᴴ * sideM (ctxSideAt p c) * ctxMatAt p c =
      (APFOne.WithTheLink.ctxMat c)ᴴ * sideM (APFOne.WithTheLink.ctxSide c) * APFOne.WithTheLink.ctxMat c := by
  obtain ⟨ω, hω, hc⟩ := under_the_tube_form_the_row_each_context_reads_at_every_place_is_the_single_links_turned p c
  ext m n
  rw [the_effect_a_context_reads, the_effect_a_context_reads, hc, hc, map_mul]
  have e : (starRingEnd ℂ) ω * ω = 1 := by
    rw [mul_comm, Complex.mul_conj, hω, Complex.ofReal_one]
  calc (starRingEnd ℂ) ω * (starRingEnd ℂ) (APFOne.WithTheLink.ctxMat c (ix (APFOne.WithTheLink.ctxSide c)) m) *
        (ω * APFOne.WithTheLink.ctxMat c (ix (APFOne.WithTheLink.ctxSide c)) n)
      = ((starRingEnd ℂ) ω * ω) * ((starRingEnd ℂ) (APFOne.WithTheLink.ctxMat c (ix (APFOne.WithTheLink.ctxSide c)) m) *
          APFOne.WithTheLink.ctxMat c (ix (APFOne.WithTheLink.ctxSide c)) n) := by ring
    _ = _ := by rw [e, one_mul]

theorem the_single_links_partway_effect_is_eight_times_its_self_adjoint_idempotent :
    (APFOne.WithTheLink.Pmat)ᴴ * sideM true * APFOne.WithTheLink.Pmat = (8 : ℂ) • ((1 / 4 : ℂ) • APFOne.WithTheLink.Pmat) := by
  ext m n
  rw [the_effect_a_context_reads]
  fin_cases m <;> fin_cases n <;> simp [APFOne.WithTheLink.Pmat, ix, Complex.ext_iff] <;> norm_num

theorem under_the_tube_form_at_every_place_the_partway_context_reads_the_single_links_self_adjoint_idempotent
    (p : V3) :
    (1 / 8 : ℂ) • ((partMat p)ᴴ * sideM true * partMat p) = (1 / 4 : ℂ) • APFOne.WithTheLink.Pmat := by
  have h : (partMat p)ᴴ * sideM true * partMat p =
      (APFOne.WithTheLink.Pmat)ᴴ * sideM true * APFOne.WithTheLink.Pmat :=
    under_the_tube_form_every_place_reads_the_single_links_four_effects p 3
  rw [h, the_single_links_partway_effect_is_eight_times_its_self_adjoint_idempotent, smul_smul]
  norm_num

/-- The builder's half of Amendment C's step 2: under the tube form, at every place, K2's clauses 4, 6, 7 (a), 8,
10 and 12 for one way and the joint, with every record weight the single link's at the origin. -/
theorem under_the_tube_form_at_every_place_k2s_clauses_4_6_7a_8_10_and_12_for_one_way_and_the_joint (p : V3) :
    -- the record weights at the place are those of the single link at the origin
    ((∀ (c : Fin 4) (v : Num4), oneWeightAt tubeFormLinks p c v = APFOne.Mirror.fourWeights v c) ∧
      ∀ (c d : Fin 4) (J : APFPaper6.TwoWays.Joint2),
        jointWeightAt tubeFormLinks p c d J = APFOne.WithTheLink.jointRecordWeight (APFOne.Quarter.witnessLinks 1) c d J) ∧
    -- clause 4
    (Algebra.adjoin ℝ (atAPlaceTube p) = ⊤ ∧
      ∀ M : Matrix Ix Ix ℂ, (∀ N ∈ atAPlaceTube p, Commute N M) → ∃ a b : ℝ, M = a • 1 + b • quarterM) ∧
    -- clause 6
    ((∀ (M : Matrix Ix Ix ℂ) (u v : Ix → ℂ), wform (M *ᵥ u) v = wform u (Mᴴ *ᵥ v)) ∧ quarterMᴴ = quarterM ^ 3 ∧
      ∀ M ∈ Algebra.adjoin ℝ (atAPlaceTube p), Mᴴ ∈ Algebra.adjoin ℝ (atAPlaceTube p)) ∧
    -- clause 7 (a), for one way and for the joint
    ((∀ v v' : Num4, weight v ≠ 0 → weight v' ≠ 0 →
        (∀ i, oneWeightAt tubeFormLinks p i v * weight v' = oneWeightAt tubeFormLinks p i v' * weight v) →
        ∃ κ : ℂ, cpart v' = κ • cpart v) ∧
      ∀ J J' : APFPaper6.TwoWays.Joint2, toC J ≠ 0 → toC J' ≠ 0 →
        ((∀ c d, jointWeightAt tubeFormLinks p c d J * (jointWeightAt tubeFormLinks p 0 0 J' + jointWeightAt tubeFormLinks p 0 1 J' + jointWeightAt tubeFormLinks p 1 0 J' + jointWeightAt tubeFormLinks p 1 1 J') =
            jointWeightAt tubeFormLinks p c d J' * (jointWeightAt tubeFormLinks p 0 0 J + jointWeightAt tubeFormLinks p 0 1 J + jointWeightAt tubeFormLinks p 1 0 J + jointWeightAt tubeFormLinks p 1 1 J)) ↔
          ∃ κ : ℂ, toC J' = κ • toC J)) ∧
    -- clause 8
    (∀ X : Matrix Ix Ix ℂ, (∀ J J' : APFPaper6.TwoWays.Joint2, wform (toC J') (X *ᵥ toC J) = 0) → X = 0) ∧
    -- clause 10
    ((∀ w s : Bool, (makingM w s)ᴴ = makingM w s ∧ makingM w s * makingM w s = makingM w s) ∧
      (∀ (c : Fin 4) (v : Num4), cpart (runThrough tubeFormLinks (wordsAt p c) (onlyAt p v) p) = ctxMatAt p c *ᵥ cpart v) ∧
      (∀ c : Fin 4, (ctxMatAt p c)ᴴ * sideM (ctxSideAt p c) * ctxMatAt p c =
        (APFOne.WithTheLink.ctxMat c)ᴴ * sideM (APFOne.WithTheLink.ctxSide c) * APFOne.WithTheLink.ctxMat c) ∧
      ((1 / 8 : ℂ) • ((partMat p)ᴴ * sideM true * partMat p) = (1 / 4 : ℂ) • APFOne.WithTheLink.Pmat ∧
        ((1 / 4 : ℂ) • APFOne.WithTheLink.Pmat)ᴴ = (1 / 4 : ℂ) • APFOne.WithTheLink.Pmat ∧
        ((1 / 4 : ℂ) • APFOne.WithTheLink.Pmat) * ((1 / 4 : ℂ) • APFOne.WithTheLink.Pmat) =
          (1 / 4 : ℂ) • APFOne.WithTheLink.Pmat ∧
        ¬ Commute ((1 / 4 : ℂ) • APFOne.WithTheLink.Pmat) (sideM true)) ∧
      ∀ M : Matrix Ix Ix ℂ, Mᴴ = M → M ∈ Algebra.adjoin ℝ (atAPlaceTube p)) ∧
    -- clause 12
    (∀ J : APFPaper6.TwoWays.Joint2, APFPaper6.TwoWays.jweight J ≠ 0 → ∃ ω : Matrix Ix Ix ℂ →ₗ[ℝ] ℝ,
      ω 1 = 1 ∧ (∀ M : Matrix Ix Ix ℂ, 0 ≤ ω (Mᴴ * M)) ∧
      (∀ e : Matrix Ix Ix ℂ, IsEffectM e → 0 ≤ ω e ∧ ω e ≤ 1) ∧
      (∀ w s : Bool, ω (makingM w s) =
        (APFPaper6.TwoWays.jweight (APFPaper6.TwoWays.gained w s J) : ℝ) / (APFPaper6.TwoWays.jweight J : ℝ)) ∧
      ∀ M : Matrix Ix Ix ℂ, ω M = stateAt (toC J) M) := by
  have htop := under_the_tube_form_at_every_place_the_one_worlds_actions_there_generate_every_complex_map_of_the_joint p
  refine ⟨⟨under_the_tube_form_at_every_place_one_ways_four_weights_are_those_of_the_single_link_at_the_origin p,
      under_the_tube_form_at_every_place_the_sixteen_joint_weights_are_those_of_the_single_link_at_the_origin p⟩,
    ⟨htop, under_the_tube_form_at_every_place_what_commutes_with_every_action_there_is_a_plus_b_times_the_quarter_turn p⟩,
    ⟨the_adjoint_for_the_weight_form_is_the_conjugate_transpose, the_common_quarter_turns_adjoint_is_three_of_it,
      fun M _ => by rw [htop]; trivial⟩,
    ⟨under_the_tube_form_at_every_place_four_record_weights_tell_numbers_apart_exactly_up_to_a_complex_multiple p,
      under_the_tube_form_at_every_place_the_worlds_sixteen_record_weights_tell_held_joints_apart_exactly_up_to_a_complex_multiple p⟩,
    the_two_ended_score_separates_maps_of_the_joint,
    ⟨fun w s => ⟨a_making_is_its_own_adjoint w s, a_making_is_idempotent w s⟩,
      at_every_place_under_the_tube_form_each_context_of_one_way_acts_by_its_matrix p,
      under_the_tube_form_every_place_reads_the_single_links_four_effects p,
      ⟨under_the_tube_form_at_every_place_the_partway_context_reads_the_single_links_self_adjoint_idempotent p,
        APFOne.WithTheLink.a_quarter_of_the_partway_word_is_a_self_adjoint_idempotent.1,
        APFOne.WithTheLink.a_quarter_of_the_partway_word_is_a_self_adjoint_idempotent.2,
        APFOne.WithTheLink.a_quarter_of_the_partway_word_does_not_commute_with_the_making⟩,
      fun M _ => by rw [htop]; trivial⟩,
    each_held_joint_gives_a_positive_unital_state⟩

end APFOne.TubeJoint
