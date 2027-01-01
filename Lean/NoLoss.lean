/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Paper

/-!
**Superposition from one sentence: a choice that keeps no record loses nothing.**
The sentence: a process that keeps no record, anywhere, erases nothing held. It is said here of a choice between runs: what could be told apart before the choice can be told apart after it, whichever of the runs were there.

1. **Two runs that differ.** Then just three accounts are left: always the first, always the second, always both.
2. **Any number of runs,** none of them singled out: always all.
3. **It can be brought back.** That was asked for before. It follows.
4. None of this turns on whether the number of runs can be seen. It is proved both ways.
5. If it is asked that a choice brought back can't be told from no choice, then the number of runs can't be seen: a reading of the bills is a difference of bills.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages
variable [Movers] {n k : ℕ}

/-! ## 1. Lists, and what tells them apart -/

/-- the runs of a set, there together -/
def together (u : Fin k → Run n) (C : Finset (Fin k)) : Merged n := (C.sort (· ≤ ·)).map u

theorem mat_together (u : Fin k → Run n) (C : Finset (Fin k)) : mat (together u C) = ∑ j ∈ C, mat1 (u j) := by
  rw [together, mat, List.map_map, ← Finset.sum_map_toList]
  exact (((C.sort_perm_toList (· ≤ ·)).map (mat1 ∘ u)).sum_eq)

theorem length_together (u : Fin k → Run n) (C : Finset (Fin k)) : (together u C).length = C.card := by simp [together]

theorem length_after (S : Merged n) (F : Fam n) : (after S F).length = S.length * F.length := by
  induction S with
  | nil => simp [after]
  | cons u S ih => rw [after, List.flatMap_cons, List.length_append, List.length_map, ← after, ih, List.length_cons]; ring

/-- **no comparison tells the two lists apart.** With `whole`, the whole of every bill can be seen, and without it only how one bill differs from another. `bills_tell` and `whole_bills_tell` say that this is what it comes to -/
def CantTell (whole : Bool) (F G : Fam n) : Prop := num F = num G ∧ (whole = true → F.length = G.length)

theorem bills_tell {V : Finset (Fin n × Bool) → ℝ} {ε : ℝ} (hε : 0 < ε) (h : ∀ K, V K = ε * K.card) (F G : Fam n) : Forcing.ToldAlike V (F.map Forcing.marks) (G.map Forcing.marks) ↔ CantTell false F G :=
  ((Paper.theorem18 hε h).1 F G).trans ⟨fun e => ⟨e, fun q => absurd q (by simp)⟩, And.left⟩

theorem whole_bills_tell (hn : 0 < n) {V : Finset (Fin n × Bool) → ℝ} {ε : ℝ} (hε : 0 < ε) (h : ∀ K, V K = ε * K.card) (F G : Fam n) :
    (∀ e, Forcing.lotBill V (F.map Forcing.marks) e = Forcing.lotBill V (G.map Forcing.marks) e) ↔ CantTell true F G :=
  (Paper.theorem47 hn hε h F G).trans ⟨fun e => ⟨e.1, fun _ => e.2⟩, fun e => ⟨e.1, e.2 rfl⟩⟩

/-- **Nothing is lost.** What could be told apart before can be told apart after, whichever of the runs were there -/
def NothingLost (whole : Bool) (u : Fin k → Run n) (p : Finset (Fin k) → ℝ) : Prop :=
  ∀ C D, 0 < p C → 0 < p D → ∀ F G : Fam n, CantTell whole (after (together u C) F) (after (together u D) G) → CantTell whole F G

/-! ## 2. Lists of any number, and of any even length that is long enough -/

/-- a place that adds nothing: some reading and its reverse -/
def pad (n : ℕ) : ℕ → Fam n
  | 0 => []
  | s + 1 => (fun _ => (true, true)) :: (fun _ => (false, false)) :: pad n s

theorem pad_num (s : ℕ) : num (pad n s) = 0 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have : num (pad n (s + 1)) = vec (fun _ => (true, true)) + (vec (fun _ => (false, false)) + num (pad n s)) := by simp [pad, num]
    rw [this, ih]; funext r; simp [vec, Simple.val]; ring

theorem pad_length (s : ℕ) : (pad n s).length = 2 * s := by
  induction s with
  | zero => rfl
  | succ s ih => simp [pad, ih]; ring

theorem lists_to_order (z : Fin n → GaussianInt) : ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∃ F : Fam n, num F = (fun r => 4 * (z r : ℂ)) ∧ F.length = 2 * L := by
  obtain ⟨F, hF⟩ := every_number z
  refine ⟨F.length, fun L hL => ⟨F ++ F ++ pad n (L - F.length), ?_, ?_⟩⟩
  · rw [num_append, num_append, pad_num, hF]; funext r; simp; ring
  · simp [pad_length]; omega

/-! ## 3. One table, every time -/

/-- the table of a set of runs, in whole numbers -/
noncomputable def tableZ (u : Fin k → Run n) (C : Finset (Fin k)) : Matrix (Fin n) (Fin n) GaussianInt := (mat_whole (together u C)).choose
theorem tableZ_is (u : Fin k → Run n) (C : Finset (Fin k)) : (tableZ u C).map GaussianInt.toComplex = mat (together u C) := (mat_whole (together u C)).choose_spec

theorem table_up (u : Fin k → Run n) (C : Finset (Fin k)) (z : Fin n → GaussianInt) (F : Fam n) (hF : num F = fun r => 4 * (z r : ℂ)) : num (after (together u C) F) = fun r => 4 * ((tableZ u C *ᵥ z) r : ℂ) := by
  rw [num_after, ← tableZ_is, hF, show (fun r => 4 * (z r : ℂ)) = (4 : ℂ) • up z from rfl, mulVec_smul, ← up_mul]; rfl

variable {whole : Bool} {u : Fin k → Run n} {p : Finset (Fin k) → ℝ}

/-- lists of the numbers asked for, that come to the same after the runs of `C` and of `D`, were the same before -/
theorem same_before (h : NothingLost whole u p) {C D : Finset (Fin k)} (hC : 0 < p C) (hD : 0 < p D) (c0 : C.card ≠ 0 ∧ D.card ≠ 0 ∨ C = D) (z w : Fin n → GaussianInt) (e : tableZ u C *ᵥ z = tableZ u D *ᵥ w) : z = w := by
  obtain ⟨L, hL⟩ := lists_to_order z; obtain ⟨L', hL'⟩ := lists_to_order w
  have lens : ∃ a b, L ≤ a ∧ L' ≤ b ∧ C.card * a = D.card * b := by
    rcases c0 with ⟨c, d⟩ | rfl
    · exact ⟨D.card * (L + L'), C.card * (L + L'), by nlinarith [Nat.pos_of_ne_zero d], by nlinarith [Nat.pos_of_ne_zero c], by ring⟩
    · exact ⟨L + L', L + L', by omega, by omega, rfl⟩
  obtain ⟨a, b, ha, hb, ab⟩ := lens
  obtain ⟨F, hF, lF⟩ := hL a ha; obtain ⟨G, hG, lG⟩ := hL' b hb
  have s := h C D hC hD F G ⟨by rw [table_up u C z F hF, table_up u D w G hG, e], fun _ => by rw [length_after, length_after, length_together, length_together, lF, lG]; linarith⟩
  funext r
  have := congrFun s.1 r
  rw [hF, hG] at this
  exact GaussianInt.toComplex_injective (mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) this)

/-- **What is ever there can be gone back along** -/
theorem table_det (h : NothingLost whole u p) {C : Finset (Fin k)} (hC : 0 < p C) : (tableZ u C).det ≠ 0 := fun d => by
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 d
  exact v0 (same_before h hC hC (.inr rfl) v 0 (by rw [hv, mulVec_zero]))

theorem not_none (hn : 0 < n) (h : NothingLost whole u p) {C : Finset (Fin k)} (hC : 0 < p C) : C.card ≠ 0 := fun c => by
  have : C = ∅ := Finset.card_eq_zero.1 c
  subst this
  have z : tableZ u ∅ = 0 := by
    have := tableZ_is u ∅; rw [mat_together, Finset.sum_empty] at this
    refine Matrix.ext fun i j => ?_
    have t := congrFun (congrFun this i) j; simpa using t
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact table_det h hC (by rw [z]; exact Matrix.det_zero)

/-- **Whichever of the runs are there, it comes to the same thing, every time** -/
theorem one_table (hn : 0 < n) (h : NothingLost whole u p) {C D : Finset (Fin k)} (hC : 0 < p C) (hD : 0 < p D) : mat (together u C) = mat (together u D) := by
  set A := tableZ u C; set B := tableZ u D
  have key : ∀ v : Fin n → GaussianInt, B.det • v = (B.adjugate * A) *ᵥ v := fun v => by
    refine same_before h hC hD (.inl ⟨not_none hn h hC, not_none hn h hD⟩) _ _ ?_
    show A *ᵥ (B.det • v) = B *ᵥ ((B.adjugate * A) *ᵥ v)
    rw [mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul, smul_mulVec]
  have m : B.det • (1 : Matrix (Fin n) (Fin n) GaussianInt) = B.adjugate * A := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← key, smul_mulVec, one_mulVec]
  have : B.det • B = B.det • A := by
    calc B.det • B = B * (B.det • 1) := by rw [Matrix.mul_smul, Matrix.mul_one]
      _ = _ := by rw [m, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  have AB : B = A := by
    refine Matrix.ext fun i j => ?_
    have := congrFun (congrFun this i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ (table_det h hD) this
  rw [← tableZ_is, ← tableZ_is, show tableZ u C = tableZ u D from AB.symm]

/-! ## 4. Two runs, and any number -/

theorem mat1_ne (hn : 0 < n) (v : Run n) : mat1 v ≠ 0 := fun e => by
  have := mat1_unitary v
  rw [e, Matrix.mul_zero] at this
  have := congrFun (congrFun this ⟨0, hn⟩) ⟨0, hn⟩; simp at this

/-- an account: a chance for each set of the runs, that just those are there -/
structure Account (p : Finset (Fin k) → ℝ) : Prop where
  pos : ∀ C, 0 ≤ p C
  one : ∑ C, p C = 1

theorem only {p : Finset (Fin k) → ℝ} (a : Account p) (C : Finset (Fin k)) (h : ∀ D, D ≠ C → ¬ 0 < p D) : p C = 1 := by
  rw [← a.one]; exact (Finset.sum_eq_single C (fun D _ hD => le_antisymm (_root_.not_lt.1 (h D hD)) (a.pos D)) (by simp)).symm

/-- **Two runs that differ, and nothing lost. Then it is always the first, or always the second, or always both** -/
theorem first_or_second_or_both (hn : 0 < n) {u : Fin 2 → Run n} {p : Finset (Fin 2) → ℝ} (a : Account p) (h : NothingLost whole u p) (differ : mat1 (u 0) ≠ mat1 (u 1)) : p {0} = 1 ∨ p {1} = 1 ∨ p {0, 1} = 1 := by
  have t0 : mat (together u {0}) = mat1 (u 0) := by rw [mat_together, Finset.sum_singleton]
  have t1 : mat (together u {1}) = mat1 (u 1) := by rw [mat_together, Finset.sum_singleton]
  have t2 : mat (together u {0, 1}) = mat1 (u 0) + mat1 (u 1) := by rw [mat_together, Finset.sum_pair (by decide)]
  have sets : ∀ C : Finset (Fin 2), C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = {0, 1} := by decide
  have none : ¬ 0 < p ∅ := fun q => not_none hn h q rfl
  have a01 : ¬ (0 < p {0} ∧ 0 < p {1}) := fun q => differ (by rw [← t0, ← t1]; exact one_table hn h q.1 q.2)
  have a02 : ¬ (0 < p {0} ∧ 0 < p {0, 1}) := fun q => mat1_ne hn (u 1) (by have := one_table hn h q.1 q.2; rw [t0, t2] at this; exact left_eq_add.1 this)
  have a12 : ¬ (0 < p {1} ∧ 0 < p {0, 1}) := fun q => mat1_ne hn (u 0) (by have := one_table hn h q.1 q.2; rw [t1, t2] at this; exact right_eq_add.1 this)
  by_cases q0 : 0 < p {0}
  · refine .inl (only a _ fun D hD q => ?_)
    rcases sets D with r | r | r | r <;> subst r
    exacts [none q, hD rfl, a01 ⟨q0, q⟩, a02 ⟨q0, q⟩]
  · by_cases q1 : 0 < p {1}
    · refine .inr (.inl (only a _ fun D hD q => ?_))
      rcases sets D with r | r | r | r <;> subst r
      exacts [none q, q0 q, hD rfl, a12 ⟨q1, q⟩]
    · refine .inr (.inr (only a _ fun D hD q => ?_))
      rcases sets D with r | r | r | r <;> subst r
      exacts [none q, q0 q, q1 q, hD rfl]

/-- **Any number of runs.** Two of them differ, none is singled out, and nothing is lost. Then all of them are there, every time -/
theorem all_of_them (hn : 0 < n) {u : Fin k → Run n} {p : Finset (Fin k) → ℝ} (a : Account p) (h : NothingLost whole u p) (alike : ∀ C D : Finset (Fin k), C.card = D.card → p C = p D) (differ : ∃ i j, mat1 (u i) ≠ mat1 (u j)) :
    p Finset.univ = 1 := by
  refine only a _ fun C hC q => ?_
  obtain ⟨i, j, d⟩ := differ
  have ne : C.card ≠ 0 := not_none hn h q
  have lt : C.card < k := by
    have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hC); rwa [Finset.card_univ, Fintype.card_fin] at this
  have ij : i ≠ j := fun e => d (by rw [e])
  obtain ⟨D, iD, Dj, hD⟩ := Finset.exists_subsuperset_card_eq (s := {i}) (t := Finset.univ.erase j) (n := C.card) (by simpa using ij) (by rw [Finset.card_singleton]; omega) (by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; omega)
  have hi : i ∈ D := iD (Finset.mem_singleton_self i)
  have hj : j ∉ D := fun m => (Finset.mem_erase.1 (Dj m)).1 rfl
  have hj' : j ∉ D.erase i := fun m => hj (Finset.mem_of_mem_erase m)
  have qD : 0 < p D := by rw [alike D C hD]; exact q
  have qE : 0 < p (insert j (D.erase i)) := by rw [alike _ C (by rw [Finset.card_insert_of_notMem hj', Finset.card_erase_of_mem hi, hD]; omega)]; exact q
  have := one_table hn h qD qE
  rw [mat_together, mat_together, Finset.sum_insert hj', ← Finset.add_sum_erase D _ hi] at this
  exact d (add_right_cancel this)

/-! ## 5. It can be brought back, and the other way about -/

/-- **What loses nothing can be brought back.** There are runs that, merged, bring every list back to what it was, a whole number of times over -/
theorem brought_back (S : Merged n) (h : ∀ F G : Fam n, CantTell whole (after S F) (after S G) → CantTell whole F G) : ∃ (R : Merged n) (c : ℕ), 1 ≤ c ∧ ∀ F : Fam n, num (after R (after S F)) = (c : ℂ) • num F := by
  obtain ⟨A, hA⟩ := mat_whole S
  have d : A.det ≠ 0 := fun d => by
    obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 d
    obtain ⟨L, hL⟩ := lists_to_order v; obtain ⟨L', hL'⟩ := lists_to_order (0 : Fin n → GaussianInt)
    obtain ⟨F, hF, lF⟩ := hL (L + L') (by omega); obtain ⟨G, hG, lG⟩ := hL' (L + L') (by omega)
    have s := h F G ⟨by
      rw [num_after, num_after, ← hA, hF, hG, show (fun r => 4 * (v r : ℂ)) = (4 : ℂ) • up v from rfl, mulVec_smul, ← up_mul, hv]
      have z : (fun r => 4 * (((0 : Fin n → GaussianInt) r : GaussianInt) : ℂ)) = 0 := by funext r; simp
      rw [z, mulVec_zero]; funext r; simp [up], fun _ => by rw [length_after, length_after, lF, lG]⟩
    refine v0 (funext fun r => ?_)
    have := congrFun s.1 r
    rw [hF, hG] at this
    exact GaussianInt.toComplex_injective (mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) this)
  obtain ⟨R, hR⟩ := every_doubled (star A.det • A.adjugate)
  have N : (star A.det * A.det : GaussianInt) = ((A.det.norm.natAbs : ℤ) : GaussianInt) := by
    rw [Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _), mul_comm]; exact (Zsqrtd.norm_eq_mul_conj _).symm
  refine ⟨R, 2 * A.det.norm.natAbs, ?_, fun F => ?_⟩
  · have := Int.natAbs_pos.2 (mt (GaussianInt.norm_eq_zero (x := A.det)).1 d); omega
  · rw [num_after, num_after, mulVec_mulVec, hR, ← hA, Matrix.smul_mul]
    have : (star A.det • A.adjugate).map GaussianInt.toComplex * A.map GaussianInt.toComplex = ((A.det.norm.natAbs : ℤ) : ℂ) • 1 := by
      rw [← Matrix.map_mul, Matrix.smul_mul, adjugate_mul, smul_smul, N]
      ext i j; by_cases e : i = j <;> simp [e, Matrix.one_apply]
    rw [this, smul_smul, smul_mulVec, one_mulVec, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]

/-- **There is such an account.** Where the runs merged can be gone back along, "always all of them" loses nothing -/
theorem all_loses_nothing {u : Fin k → Run n} (unit : IsUnit (mat (together u Finset.univ))) (hk : 0 < k) : NothingLost whole u fun C => if C = Finset.univ then 1 else 0 := by
  intro C D hC hD F G e
  have c : C = Finset.univ := by by_contra q; simp [q] at hC
  have d : D = Finset.univ := by by_contra q; simp [q] at hD
  subst c; subst d
  refine ⟨?_, fun w => ?_⟩
  · have := e.1; rw [num_after, num_after] at this
    exact Matrix.mulVec_injective_of_isUnit unit this
  · have := e.2 w; rw [length_after, length_after, length_together, Finset.card_univ, Fintype.card_fin] at this
    exact Nat.eq_of_mul_eq_mul_left hk this

end Minimal.Stages
#print axioms Minimal.Stages.first_or_second_or_both
#print axioms Minimal.Stages.all_of_them
#print axioms Minimal.Stages.brought_back
#print axioms Minimal.Stages.all_loses_nothing
#print axioms Minimal.Stages.bills_tell
#print axioms Minimal.Stages.whole_bills_tell
