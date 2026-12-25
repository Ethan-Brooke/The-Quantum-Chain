/-
name: APFSib_In_any_context_whose_own_steps_can_do_the_common_knock_the_score_is_a_bill_of_a_closed_run_and_families_are_told_alike_exactly_when_they_come_to_one_vector
title: In any context whose own steps can do the common knock the score is a bill of a closed run and families are told alike exactly when they come to one vector
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 What is asked of the holds: doing nothing is one, one after another is one, each has a way back, and the common knock is one. It is not asked how many there are or what they join. A thing rests in a context when every hold of it goes with it. The last theorem is on one ring that can only be turned over and back, where a quarter turn goes with all that rests and is never had.
 Proved here: settled, every_context_has_them, ph_all, phases_raised, taken_is, count_marks, the_bill_of_a_closed_run, the_score_is_a_bill, score_sum, self_re, nought_of_self, told_alike_exactly_when_one_vector, Whole.add, Whole.mul, Whole.star, whole_zero, whole_one, whole_sum, whole_prod, self_ne, product_whole, product_with, size_counts, what_goes_with_all_that_rests, whole_entry, whole_merge, own_merges_go, own_events_leave_alone, the_common_knock_is_needed.
note: Sib 698, passed by Auditor 331 as a conditional characterization, to be kept beside the ruled ends and not put in their place. The closing tests and the preparations are supplied. The common knock is asked, and something weaker would do: that some whole number of times it is a merge of the context's own holds. A companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world: record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatIsAskedOfTheHoldsOfAContextAndWhatItIsForAThingToRestInIt

set_option autoImplicit false

namespace APFSib.AnyContext

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable Matrix

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K3OnTheOccupant hiding IsLoop loop_iff

open APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open APFSib.ClosingOnTheOccupant hiding share Question Asked Change paid sound fragment changes the_bills_say the_share_is_a_trace every_channel_is_approached every_measurement_is_approached every_change_is_a_channel the_far_end_as_ruled

open APFBuilder.AddedUp

open APFSib.EveryContext

open APFSib.FewerMoves (runNum_app)

open scoped ComplexOrder

variable {n : ℕ}

/-- a matrix is settled by what it does to the numbers of readings -/
theorem settled (M : Matrix (Fin n) (Fin n) ℂ) (h : ∀ o : Outs n, M *ᵥ phases o = phases o) : M = 1 := by
  have e := fun o => by simpa [sub_mulVec] using sub_eq_zero.2 (h o)
  ext a r
  let o : Outs n := fun _ => false
  let o' : Outs n := fun i => decide (i.1 = r)
  have d : phases o - phases o' = Pi.single r 2 := by
    funext s
    by_cases c : s = r
    · subst c; simp [phases, ph, o, o']; norm_num
    · simp [phases, ph, o, o', c]
  have := congrArg (fun v => v a) (show M *ᵥ Pi.single r 2 = Pi.single r 2 by rw [← d, mulVec_sub, h, h])
  simp only [mulVec, dotProduct_single, Pi.single_apply] at this
  have two : (2 : ℂ) ≠ 0 := by norm_num
  rw [Matrix.one_apply]
  by_cases c : a = r
  · rw [if_pos c] at this ⊢; exact mul_right_cancel₀ two (by rw [this, one_mul])
  · rw [if_neg c] at this ⊢; exact (mul_eq_zero.1 this).resolve_right two

/-- **Every context has them,** if its own steps can do the common knock -/
theorem every_context_has_them (F : Context n) (knock : ∃ w ∈ holdsIn F, ract w = Complex.I • 1) : SomeHolds (holdsIn F) where
  nil := doing_nothing_is_a_hold F
  app := fun _ h _ h' => one_after_another F h h'
  knock := knock
  back := fun w hw => by
    obtain ⟨w', hw', e⟩ := back_again F hw
    refine ⟨w', hw', ?_⟩
    have one : ract w' * ract w = 1 := settled _ fun o => by rw [← mulVec_mulVec, ← a_run_does_what_its_matrix_does, ← a_run_does_what_its_matrix_does, e]
    calc ract w' = ract w' * (ract w * (ract w)ᴴ) := by rw [mul_eq_one_comm.1 (ract_unitary w), Matrix.mul_one]
      _ = (ract w)ᴴ := by rw [← Matrix.mul_assoc, one, Matrix.one_mul]

theorem ph_all : ∀ a b : Bool, (if a = true then (1 : ℝ) else 0) + (if b = true then 1 else 0) = 1 - (ph a b).re := by
  intro a b; cases a <;> cases b <;> simp [ph]

theorem phases_raised : phases (fun _ : Fin n × Bool => true) = fun _ => -1 := by funext r; simp [phases, ph]

theorem taken_is (w : List (RMove n)) : taken w = -phases (doneTo (holdsOf w) fun _ => true) := by
  rw [a_run_does_what_its_matrix_does, phases_raised, taken, ← Matrix.mulVec_neg]; congr 1; funext r; simp

theorem count_marks (o : Outs n) : ((Finset.univ.filter fun i => o i = true).card : ℝ) = n - (∑ r, phases o r).re := by
  rw [Finset.card_filter]
  push_cast
  rw [Fintype.sum_prod_type, Complex.re_sum]
  have : ∀ r : Fin n, ∑ b : Bool, (if o (r, b) = true then (1 : ℝ) else 0) = 1 - (phases o r).re := fun r => by
    rw [Fintype.sum_bool, add_comm]; exact ph_all _ _
  simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem the_bill_of_a_closed_run (eps : ℝ) (w : List (RMove n)) : eps * (standing w).card - eps * (2 * n) / 2 = eps * ((fun _ => 1 : Fin n → ℂ) ⬝ᵥ taken w).re := by
  rw [standing, count_marks, taken_is]
  simp only [dotProduct, one_mul, Pi.neg_apply, Finset.sum_neg_distrib, Complex.neg_re]
  ring

variable {A : Set (List (RMove n))}

/-- **1. The score is had by a closed run of the context's own** -/
theorem the_score_is_a_bill (h : SomeHolds A) (eps : ℝ) {v w : List (RMove n)} (hv : v ∈ A) (hw : w ∈ A) :
    ∃ t ∈ A, ract t = (ract v)ᴴ * ract w ∧ eps * (standing t).card - eps * (2 * n) / 2 = eps * score v w := by
  obtain ⟨v', hv', e⟩ := h.back v hv
  refine ⟨v' ++ w, h.app _ hv' _ hw, by rw [ract_app, e], ?_⟩
  rw [the_bill_of_a_closed_run, score, taken, ract_app, e, taken, taken, star_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  congr 3; congr 1; funext r; simp

theorem score_sum (v : List (RMove n)) (S : List (List (RMove n))) : (S.map (score v)).sum = (star (taken v) ⬝ᵥ comesTo S).re := by
  induction S with
  | nil => simp [comesTo]
  | cons w S ih => rw [List.map_cons, List.sum_cons, ih, comesTo, comesTo, List.map_cons, List.sum_cons, dotProduct_add, Complex.add_re]; rfl

theorem self_re {ι : Type*} [Fintype ι] (x : ι → ℂ) : star x ⬝ᵥ x = ((∑ r, Complex.normSq (x r) : ℝ) : ℂ) := by
  rw [dotProduct]; push_cast; exact Finset.sum_congr rfl fun r _ => by rw [Pi.star_apply, Complex.normSq_eq_conj_mul_self]; rfl

theorem nought_of_self {ι : Type*} [Fintype ι] {x : ι → ℂ} (h : (star x ⬝ᵥ x).re = 0) : x = 0 := by
  rw [self_re, Complex.ofReal_re, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _] at h
  funext r; exact Complex.normSq_eq_zero.1 (h r (Finset.mem_univ _))

/-- **1. Two families are told alike by every closed run exactly when they come to one vector** -/
theorem told_alike_exactly_when_one_vector {S S' : List (List (RMove n))} (hS : There A S) (hS' : There A S') :
    (∀ v ∈ A, (S.map (score v)).sum = (S'.map (score v)).sum) ↔ comesTo S = comesTo S' := by
  refine ⟨fun h => ?_, fun h v _ => by rw [score_sum, score_sum, h]⟩
  have one : ∀ v ∈ A, (star (taken v) ⬝ᵥ (comesTo S - comesTo S')).re = 0 := fun v hv => by
    rw [dotProduct_sub, Complex.sub_re, ← score_sum, ← score_sum, h v hv, sub_self]
  have fam : ∀ L, There A L → (star (comesTo L) ⬝ᵥ (comesTo S - comesTo S')).re = 0 := fun L hL => by
    induction L with
    | nil => simp [comesTo]
    | cons v L ih =>
      rw [show comesTo (v :: L) = taken v + comesTo L by simp [comesTo], star_add, add_dotProduct, Complex.add_re, one v (hL v (by simp)), ih fun w hw => hL w (by simp [hw]), add_zero]
  refine sub_eq_zero.1 (nought_of_self ?_)
  rw [star_sub, sub_dotProduct, Complex.sub_re, fam S hS, fam S' hS', sub_zero]

theorem Whole.add {z w : ℂ} : Whole z → Whole w → Whole (z + w) := fun ⟨a, b, h⟩ ⟨c, d, k⟩ => ⟨a + c, b + d, by rw [h, k]; push_cast; ring⟩

theorem Whole.mul {z w : ℂ} : Whole z → Whole w → Whole (z * w) := fun ⟨a, b, h⟩ ⟨c, d, k⟩ =>
  ⟨a * c - b * d, a * d + b * c, by rw [h, k]; push_cast; linear_combination ((b : ℂ) * d) * Complex.I_mul_I⟩

theorem Whole.star {z : ℂ} : Whole z → Whole (star z) := fun ⟨a, b, h⟩ => ⟨a, -b, by rw [h]; simp⟩

theorem whole_zero : Whole 0 := ⟨0, 0, by simp⟩

theorem whole_one : Whole 1 := ⟨1, 0, by simp⟩

theorem whole_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, Whole (f i)) : Whole (∑ i ∈ s, f i) := Finset.sum_induction f Whole (fun _ _ => Whole.add) whole_zero h

theorem whole_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, Whole (f i)) : Whole (∏ i ∈ s, f i) := Finset.prod_induction f Whole (fun _ _ => Whole.mul) whole_one h

section whole

variable {ι : Type} [Fintype ι] {L : Set (ι → ℂ)}

theorem self_ne {x : ι → ℂ} (h : x ≠ 0) : star x ⬝ᵥ x ≠ 0 := fun e => h (nought_of_self (by rw [e]; rfl))

theorem product_whole {x y : ι → ℂ} (hx : ∀ r, Whole (x r)) (hy : ∀ r, Whole (y r)) : Whole (star x ⬝ᵥ y) := whole_sum _ _ fun r _ => (hx r).star.mul (hy r)

theorem product_with {m : ℕ} {E : Fin m → ι → ℂ} (h : ∀ j k, j ≠ k → star (E j) ⬝ᵥ E k = 0) (a : Fin m → ℂ) (k : Fin m) : star (E k) ⬝ᵥ ∑ j, a j • E j = a k * (star (E k) ⬝ᵥ E k) := by
  rw [dotProduct_sum, Finset.sum_eq_single k (fun j _ c => by rw [dotProduct_smul, h k j c.symm, smul_zero]) (by simp), dotProduct_smul, smul_eq_mul]

/-- a size in whole numbers is a whole number, one or more -/
theorem size_counts {x : ι → ℂ} (w : ∀ r, Whole (x r)) (x0 : x ≠ 0) : ∃ k : ℕ, 1 ≤ k ∧ star x ⬝ᵥ x = k := by
  obtain ⟨a, b, e⟩ := product_whole w w
  have s := self_re x
  have pos : 0 < ∑ r, Complex.normSq (x r) := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) fun z => self_ne x0 (by rw [s, ← z]; simp)
  rw [s] at e
  have re := congrArg Complex.re e
  have im := congrArg Complex.im e
  simp at re im
  have b0 : b = 0 := by exact_mod_cast im.symm
  subst b0
  have ap : 0 < a := by rw [re] at pos; exact_mod_cast pos
  refine ⟨a.toNat, by omega, ?_⟩
  rw [s, e]
  have : ((a.toNat : ℤ) : ℂ) = a := by rw [Int.toNat_of_nonneg ap.le]
  rw [Int.cast_zero, zero_mul, add_zero, ← this, Int.cast_natCast]

end whole

/-- what goes with everything that rests is made of the holds -/
theorem what_goes_with_all_that_rests (h : SomeHolds A) {M : Matrix (Fin n) (Fin n) ℂ} (hM : GoesWithAll A M) : M ∈ Submodule.span ℂ (ract '' A) := by
  classical
  set G := (finitely_many A).toFinset with hG
  have mem : ∀ g, g ∈ G ↔ ∃ w ∈ A, ract w = g := fun g => by simp [hG]
  have uni : ∀ g ∈ G, gᴴ * g = 1 := fun g hg => by obtain ⟨w, _, rfl⟩ := (mem g).1 hg; exact ract_unitary w
  have mul : ∀ h ∈ G, ∀ g ∈ G, h * g ∈ G := fun a ha g hg => by
    obtain ⟨w, hw, rfl⟩ := (mem a).1 ha; obtain ⟨w', hw', rfl⟩ := (mem g).1 hg
    exact (mem _).2 ⟨_, h.app _ hw _ hw', ract_app _ _⟩
  have rest : ∀ b d : Fin n, Rests A (∑ g ∈ G, g * Matrix.single b d (1 : ℂ) * gᴴ) := fun b d w hw => by
    set C := ∑ g ∈ G, g * Matrix.single b d (1 : ℂ) * gᴴ with hC
    have go : ract w * C * (ract w)ᴴ = C := by
      have hh := (mem _).2 ⟨w, hw, rfl⟩
      have inj : Set.InjOn (fun g => ract w * g) G := fun x _ y _ e => by
        have := congrArg (fun z => (ract w)ᴴ * z) e; simpa [← Matrix.mul_assoc, uni _ hh] using this
      have im : G.image (fun g => ract w * g) = G := Finset.eq_of_subset_of_card_le (fun x hx => by
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx; exact mul _ hh g hg) (by rw [Finset.card_image_of_injOn inj])
      conv_rhs => rw [hC, ← im, Finset.sum_image inj]
      rw [hC, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun g _ => by simp only [conjTranspose_mul, Matrix.mul_assoc]
    calc ract w * C = ract w * C * ((ract w)ᴴ * ract w) := by rw [ract_unitary, Matrix.mul_one]
      _ = ract w * C * (ract w)ᴴ * ract w := by simp only [Matrix.mul_assoc]
      _ = C * ract w := by rw [go]
  let T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun Z => ∑ g ∈ G, (gᴴ * Z).trace • g
      map_add' := fun X Y => by simp only [Matrix.mul_add, trace_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c X => by simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have Tdef : ∀ Z, T Z = ∑ g ∈ G, (gᴴ * Z).trace • g := fun _ => rfl
  have en : ∀ (X Y : Matrix (Fin n) (Fin n) ℂ) (a b c d : Fin n), (X * Matrix.single b d (1 : ℂ) * Y) a c = X a b * Y d c := fun X Y a b c d => by
    rw [Matrix.mul_apply, Finset.sum_eq_single d (fun x _ hx => by simp [Matrix.mul_apply, Ne.symm hx]) (by simp)]
    simp [Matrix.mul_apply, Matrix.single_apply]
  have pass : ∀ Z, M * T Z = T (M * Z) := fun Z => by
    ext a b
    have k : ∀ c d : Fin n, ∑ g ∈ G, (M * g) a b * gᴴ d c = ∑ g ∈ G, g a b * (gᴴ * M) d c := fun c d => by
      have := congrFun (congrFun (hM _ (rest b d)) a) c
      rw [Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply, Matrix.sum_apply] at this
      rw [← Finset.sum_congr rfl fun g _ => (show (M * (g * Matrix.single b d (1 : ℂ) * gᴴ)) a c = (M * g) a b * gᴴ d c by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, en]), this]
      exact Finset.sum_congr rfl fun g _ => by rw [Matrix.mul_assoc (g * _), en]
    rw [Tdef, Tdef, Finset.mul_sum, Matrix.sum_apply, Matrix.sum_apply]
    have l : ∀ g, (M * ((gᴴ * Z).trace • g)) a b = ∑ d, ∑ c, Z c d * ((M * g) a b * gᴴ d c) := fun g => by
      rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Finset.sum_mul]
      exact Finset.sum_congr rfl fun d _ => by rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ => by ring
    have r : ∀ g, ((gᴴ * (M * Z)).trace • g) a b = ∑ d, ∑ c, Z c d * (g a b * (gᴴ * M) d c) := fun g => by
      rw [← Matrix.mul_assoc, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Finset.sum_mul]
      exact Finset.sum_congr rfl fun d _ => by rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ => by ring
    simp only [l, r]
    rw [Finset.sum_comm, Finset.sum_comm (s := G)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm, Finset.sum_comm (s := G)]
    exact Finset.sum_congr rfl fun c _ => by rw [← Finset.mul_sum, ← Finset.mul_sum, k]
  set W := Submodule.span ℂ (ract '' A) with hW
  have inW : ∀ Z, T Z ∈ W := fun Z => Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ (Submodule.subset_span (by obtain ⟨w, hw, e⟩ := (mem g).1 hg; exact ⟨w, hw, e⟩))
  let R : W →ₗ[ℂ] W := (T.comp W.subtype).codRestrict W fun Z => inW Z
  have inj : Function.Injective R := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨Z, hZ⟩ e
    have e' : T Z = 0 := congrArg Subtype.val e
    have z : ∑ g ∈ G, ((Complex.normSq (gᴴ * Z).trace : ℝ) : ℂ) = 0 := by
      have := congrArg (fun Y => (Zᴴ * Y).trace) e'
      simp only [Tdef, Finset.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul, Matrix.mul_zero, trace_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Complex.normSq_eq_conj_mul_self, mul_comm]; congr 1
      rw [starRingEnd_apply, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
    have zr : ∑ g ∈ G, Complex.normSq (gᴴ * Z).trace = 0 := by exact_mod_cast z
    have z' : ∀ g ∈ G, (gᴴ * Z).trace = 0 := fun g hg => Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).1 zr g hg)
    have all : ∀ Y ∈ W, (Yᴴ * Z).trace = 0 := fun Y hY => by
      induction hY using Submodule.span_induction with
      | mem x hx => obtain ⟨w, hw, rfl⟩ := hx; exact z' _ ((mem _).2 ⟨w, hw, rfl⟩)
      | zero => simp
      | add x y _ _ a b => rw [conjTranspose_add, Matrix.add_mul, trace_add, a, b, add_zero]
      | smul c x _ a => rw [conjTranspose_smul, smul_mul_assoc, trace_smul, a, smul_zero]
    exact Subtype.ext (trace_conjTranspose_mul_self_eq_zero_iff.1 (all Z hZ))
  obtain ⟨Z, hZ⟩ := LinearMap.injective_iff_surjective.1 inj ⟨1, Submodule.subset_span ⟨[], h.nil, by simp [ract]⟩⟩
  have hZ' : T Z = 1 := congrArg Subtype.val hZ
  rw [← Matrix.mul_one M, ← hZ', pass]; exact inW _

theorem whole_entry (w : List (RMove n)) (a b : Fin n) : Whole (ract w a b) := by
  rw [← APFSib.K2OnTallies.ractZ_map, Matrix.map_apply, GaussianInt.toComplex_def]; exact ⟨_, _, rfl⟩

theorem whole_merge (S : List (List (RMove n))) (a b : Fin n) : Whole (runNum S a b) := by
  induction S with
  | nil => simpa [runNum] using whole_zero
  | cons w S ih => rw [show runNum (w :: S) = ract w + runNum S by simp [runNum], Matrix.add_apply]; exact (whole_entry w a b).add ih

theorem own_merges_go (S : List (List (RMove n))) (hS : There A S) : GoesWithAll A (runNum S) := fun K hK => by
  induction S with
  | nil => simp [runNum]
  | cons w S ih => rw [show runNum (w :: S) = ract w + runNum S by simp [runNum], Matrix.add_mul, Matrix.mul_add, hK w (hS w (by simp)), ih fun v hv => hS v (by simp [hv])]

theorem own_events_leave_alone (E : Event n) (h : ThereEv A E) : LeavesAlone A E := fun S hS => own_merges_go S (h S hS)

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

/-- **The common knock is needed.** One ring that can only be turned over and back: three of the four conditions are met, and a quarter turn goes with all that rests, but it is never had -/
theorem the_common_knock_is_needed : ∃ A : Set (List (RMove 1)), [] ∈ A ∧ (∀ w ∈ A, ∀ w' ∈ A, w ++ w' ∈ A) ∧ (∀ w ∈ A, ∃ w' ∈ A, ract w' = (ract w)ᴴ) ∧
    GoesWithAll A (runNum [[.knock 0]]) ∧ ¬ ∃ k : ℕ, 1 ≤ k ∧ ∃ S', There A S' ∧ runNum S' = (k : ℂ) • runNum [[.knock 0]] := by
  refine ⟨{w | ract w = 1 ∨ ract w = -1}, Or.inl (by simp [ract]), ?_, ?_, ?_, ?_⟩
  · intro w a w' b
    change ract w = 1 ∨ ract w = -1 at a; change ract w' = 1 ∨ ract w' = -1 at b; show ract (w ++ w') = 1 ∨ ract (w ++ w') = -1
    rw [ract_app]; rcases a with a | a <;> rcases b with b | b <;> simp [a, b]
  · intro w a
    exact ⟨w, a, by rcases (a : ract w = 1 ∨ ract w = -1) with a | a <;> simp [a]⟩
  · intro K _
    ext a b; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; simp [Matrix.mul_apply, mul_comm]
  · rintro ⟨k, hk, S', hS', e⟩
    have real : ∀ S : List (List (RMove 1)), (∀ w ∈ S, ract w = 1 ∨ ract w = -1) → (runNum S 0 0).im = 0 := fun S h => by
      induction S with
      | nil => simp [runNum]
      | cons w S ih =>
        rw [show runNum (w :: S) = ract w + runNum S by simp [runNum], Matrix.add_apply, Complex.add_im, ih fun v hv => h v (by simp [hv])]
        rcases h w (by simp) with a | a <;> simp [a]
    have := real S' hS'
    rw [e] at this
    simp [runNum, ract, rmat, APFOccupant.RingWords.D] at this
    omega

end APFSib.AnyContext
