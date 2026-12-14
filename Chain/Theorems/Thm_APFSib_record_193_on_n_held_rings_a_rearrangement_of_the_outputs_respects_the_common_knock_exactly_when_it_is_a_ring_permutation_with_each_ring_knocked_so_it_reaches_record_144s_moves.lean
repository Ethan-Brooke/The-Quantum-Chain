/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_record_193_on_n_held_rings_a_rearrangement_of_the_outputs_respects_the_common_knock_exactly_when_it_is_a_ring_permutation_with_each_ring_knocked_so_it_reaches_record_144s_moves
title: Record 193 on n held rings. A rearrangement of the outputs respects the common knock exactly when it is a ring
 permutation with each ring knocked; so it reaches every move of record 144's ends, and no other
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: MSG builder 367 (23:14), the ask to Sib; record 193 (C1); pass 646 (two rings, by script: 32 of 384). Used:
 the master's RMove, rmat, ract, D, P and headTurn; the packet's definitions of the outputs, rearr, cknock, mono, ph,
 phases, unitOf, knocksOf and monoRun.
status: THEOREMS. Not a ruling. Record 193 is adopted, not derived; this file derives nothing of it. It shows what
 C1's typed clauses (a rearrangement of the outputs, each turned over or not, that respects the common knock) pick out
 on any number of held rings, and how that meets the moves of record 144's four ends.
statement: in words. n held rings; the outputs are each ring's marks 3 and 7.
 1. (respects_iff) A rearrangement of the outputs, each turned over or not, respects the common knock exactly when it
    is a ring permutation with each ring knocked none, once, twice or three times. On two rings that is 2 times 16,
    the 32 of pass 646; on n rings, n factorial times 4 to the n.
 2. (phases_rearr) Read through the rings' phases, such a step is the matrix diagonal(units) times P sigma: the
    matrix of a run of the ends' own moves (each ring knocked, after the exchange sigma).
 3. (every_move_is_a_C1_step) Conversely every move of the ends is such a step: one ring's knock D k, every exchange
    of rings P sigma, and every heading turn headTurn j k (j and k different); and so is every run of them.
 4. (the_mirror_is_no_C1_step) Control: one ring's mark 7 turned over, nothing moved, does not respect the common
    knock.
 So on outputs C1's two typed clauses carry exactly the group the four ends' moves generate on n rings: none
 missing, none more, the mirror out. Not shown here: the step on whole held states (pass 647); C1's other clauses
 (K1's table, no record in any party, a reverse that is a hold, reached from doing nothing), which record 193 adopts;
 the reading of a tally's number memberwise, which is the ends' own construction (knockedAt) as under record 144.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheOutputsOfAContextOfNHeldRingsARearrangementTheCommonKnockARingPermutationWithEachRingKnockedAndTheRingsPhases
import Definitions.Def_APFSib_TheHeadingTurnOfTwoRingsOfAContextAndTheRealAlgebraTheRingKnocksAndHeadingTurnsGenerate

set_option autoImplicit false

namespace APFSib.MobiusOccupant.ContextHoldReach

open Complex Matrix APFOccupant.RingWords APFOccupant.RingWordsSpread APFSib.HeadingTurn

variable {n : ℕ}

theorem places_agree {q q' : Fin n × Bool} {c c' : Bool}
    (h : ∀ o : Outs n, xor (o q) c = xor (o q') c') : q = q' ∧ c = c' := by
  have h0 := h (fun _ => false)
  simp only [Bool.false_xor] at h0
  refine ⟨?_, h0⟩
  by_contra hq
  have h1 := h (fun p => decide (p = q))
  simp only [decide_true] at h1
  rw [decide_eq_false (Ne.symm hq), h0] at h1
  cases c' <;> simp at h1

theorem mono_respects (σ : Equiv.Perm (Fin n)) (b c : Fin n → Bool) : Respects (mono σ b c) := by
  intro o
  funext p
  obtain ⟨r, x⟩ := p
  simp only [mono, cknock]
  cases x <;> cases b r <;> cases c r <;> simp

theorem mono_is_rearr (σ : Equiv.Perm (Fin n)) (b c : Fin n → Bool) :
    ∃ π s, ∀ o : Outs n, rearr π s o = mono σ b c o := by
  let π : Equiv.Perm (Fin n × Bool) :=
    { toFun := fun p => (σ p.1, xor p.2 (b p.1))
      invFun := fun q => (σ.symm q.1, xor q.2 (b (σ.symm q.1)))
      left_inv := fun p => by simp
      right_inv := fun q => by simp }
  exact ⟨π, fun p => xor (c p.1) (p.2 && b p.1), fun o => rfl⟩

/-- 1. A rearrangement respects the common knock exactly when it is a ring permutation with each ring knocked. -/
theorem respects_iff (π : Equiv.Perm (Fin n × Bool)) (s : Fin n × Bool → Bool) :
    Respects (rearr π s) ↔ ∃ σ b c, ∀ o : Outs n, rearr π s o = mono σ b c o := by
  constructor
  · intro h
    have key : ∀ r : Fin n, ((π (r, false)).1, !(π (r, false)).2) = π (r, true) ∧
        xor (!(π (r, false)).2) (s (r, false)) = xor (s (r, true)) true := by
      intro r
      exact places_agree fun o => by
        simpa only [rearr, cknock, Bool.not_false, Bool.xor_assoc] using congrFun (h o) (r, false)
    let σf : Fin n → Fin n := fun r => (π (r, false)).1
    have hinj : Function.Injective σf := by
      intro r r' hrr
      by_contra hne
      have hb : (π (r, false)).2 ≠ (π (r', false)).2 := by
        intro hb2
        have : π (r, false) = π (r', false) := Prod.ext hrr hb2
        exact hne (by simpa using π.injective this)
      have : π (r, true) = π (r', false) := by
        rw [← (key r).1]
        refine Prod.ext hrr ?_
        cases h1 : (π (r, false)).2 <;> cases h2 : (π (r', false)).2 <;> simp_all
      have := π.injective this
      simp at this
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σf hinj.bijective_of_finite
    refine ⟨σ, fun r => (π (r, false)).2, fun r => s (r, false), fun o => ?_⟩
    funext p
    obtain ⟨r, x⟩ := p
    have hsr : s (r, true) = xor (π (r, false)).2 (s (r, false)) := by
      have := (key r).2
      cases h1 : (π (r, false)).2 <;> cases h2 : s (r, false) <;> cases h3 : s (r, true) <;> simp_all
    have hpf : π (r, false) = (σ r, (π (r, false)).2) := rfl
    cases x
    · simp only [rearr, mono, Bool.false_xor, Bool.false_and, Bool.xor_false]
      rw [← hpf]
    · simp only [rearr, mono, Bool.true_xor, Bool.true_and]
      rw [← (key r).1, hsr, Bool.xor_comm (π (r, false)).2 (s (r, false))]
      rfl
  · rintro ⟨σ, b, c, hf⟩ o
    have hfun : rearr π s = mono σ b c := funext hf
    rw [hfun]
    exact mono_respects σ b c o

theorem diag_P_mulVec (u : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (z : Fin n → ℂ) :
    (diagonal u * P σ) *ᵥ z = fun r => u r * z (σ r) := by
  funext r
  simp [Matrix.mulVec, dotProduct, diagonal_mul, P, mul_ite, ite_mul, Finset.sum_ite_eq']

theorem phases_mono (σ : Equiv.Perm (Fin n)) (b c : Fin n → Bool) (o : Outs n) :
    phases (mono σ b c o) = (diagonal (fun r => unitOf (b r) (c r)) * P σ) *ᵥ phases o := by
  rw [diag_P_mulVec]
  funext r
  simp only [phases, mono, Bool.false_xor, Bool.true_xor, Bool.false_and, Bool.true_and, Bool.xor_false]
  cases hb : b r <;> cases hc : c r <;> cases hx : o (σ r, false) <;> cases hy : o (σ r, true) <;>
    simp [ph, unitOf, hx, hy]

theorem ract_append (w w' : List (RMove n)) : ract (w ++ w') = ract w * ract w' := by
  induction w with
  | nil => simp [ract]
  | cons m w ih => simp [ract, ih, Matrix.mul_assoc]

theorem ract_knocks (l : List (Fin n)) :
    ract (l.map RMove.knock) = diagonal (fun a => I ^ l.count a) := by
  induction l with
  | nil => simp [ract]
  | cons r l ih =>
    rw [List.map_cons, ract, ih, rmat, D, diagonal_mul_diagonal]
    congr 1
    funext a
    by_cases h : a = r
    · subst h
      simp [pow_succ, mul_comm]
    · simp [Function.update, h, Ne.symm h]

theorem count_flatMap_replicate (f : Fin n → ℕ) (a : Fin n) :
    ((List.finRange n).flatMap fun r => List.replicate (f r) r).count a = f a := by
  rw [List.count_flatMap]
  simp only [Function.comp_def, List.count_replicate, beq_iff_eq]
  rw [← Fin.sum_univ_def (fun r => if r = a then f r else 0)]
  simp

theorem unitOf_eq (x y : Bool) : I ^ knocksOf x y = unitOf x y := by
  cases x <;> cases y <;> simp [knocksOf, unitOf, pow_succ]

/-- 2. A ring permutation with each ring knocked is, on the phases, the matrix of a run of the ends' own moves. -/
theorem ract_monoRun (σ : Equiv.Perm (Fin n)) (b c : Fin n → Bool) :
    ract (monoRun σ b c) = diagonal (fun r => unitOf (b r) (c r)) * P σ := by
  rw [monoRun, ract_append, ract_knocks]
  simp only [count_flatMap_replicate, unitOf_eq, ract, rmat, Matrix.mul_one]

/-- 2. Every step that respects the common knock acts on the phases as the matrix of a run of the ends' own moves. -/
theorem phases_rearr (π : Equiv.Perm (Fin n × Bool)) (s : Fin n × Bool → Bool) (h : Respects (rearr π s)) :
    ∃ w : List (RMove n), ∀ o : Outs n, phases (rearr π s o) = ract w *ᵥ phases o := by
  obtain ⟨σ, b, c, hf⟩ := (respects_iff π s).1 h
  exact ⟨monoRun σ b c, fun o => by rw [hf, phases_mono, ract_monoRun]⟩

theorem P_one' : P (1 : Equiv.Perm (Fin n)) = 1 := by
  ext a b
  simp [P, Matrix.one_apply, eq_comm]

theorem diag_P_one_knock (k : Fin n) :
    diagonal (fun r => unitOf (decide (r = k)) (decide (r = k))) * P (1 : Equiv.Perm (Fin n)) = D k := by
  rw [P_one', Matrix.mul_one, D]
  congr 1
  funext r
  by_cases h : r = k
  · subst h; simp [unitOf]
  · simp [unitOf, Function.update, h]

theorem diag_P_exch (σ : Equiv.Perm (Fin n)) :
    diagonal (fun _ => unitOf false false) * P σ = P σ := by
  simp [unitOf]

theorem diag_P_headTurn (j k : Fin n) (hjk : j ≠ k) :
    diagonal (fun r => unitOf false (decide (r = j))) * P (Equiv.swap j k) = headTurn j k := by
  ext a x
  simp only [diagonal_mul, P, headTurn, of_apply]
  by_cases ha : a = j
  · subst ha
    by_cases hx : x = k
    · subst hx; simp [unitOf, Equiv.swap_apply_left]
    · simp [unitOf, Equiv.swap_apply_left, hx, hjk]
  · by_cases hak : a = k
    · subst hak
      by_cases hx : x = j
      · subst hx; simp [unitOf, Equiv.swap_apply_right, ha, hjk]
      · simp [unitOf, Equiv.swap_apply_right, ha, hx]
    · rw [Equiv.swap_apply_of_ne_of_ne ha hak]
      by_cases hx : x = a
      · subst hx; simp [unitOf, ha, hak]
      · simp [unitOf, ha, hak, hx, Ne.symm hx]

theorem realises_of_mono (σ : Equiv.Perm (Fin n)) (b c : Fin n → Bool) :
    Realises (diagonal (fun r => unitOf (b r) (c r)) * P σ) := by
  obtain ⟨π, s, hf⟩ := mono_is_rearr σ b c
  have hfun : rearr π s = mono σ b c := funext hf
  refine ⟨π, s, ?_, fun o => ?_⟩
  · rw [hfun]; exact mono_respects σ b c
  · rw [hf, phases_mono]

/-- 3. Every move of the ends is a step that respects the common knock: one ring's knock, every exchange. -/
theorem every_move_is_a_C1_step (m : RMove n) : Realises (rmat m) := by
  cases m with
  | knock k =>
    have := realises_of_mono (1 : Equiv.Perm (Fin n)) (fun r => decide (r = k)) (fun r => decide (r = k))
    rwa [diag_P_one_knock] at this
  | exch σ =>
    have := realises_of_mono σ (fun _ => false) (fun _ => false)
    rwa [diag_P_exch] at this

/-- 3. Every heading turn of two different rings is such a step. -/
theorem every_heading_turn_is_a_C1_step (j k : Fin n) (hjk : j ≠ k) : Realises (headTurn j k) := by
  have := realises_of_mono (Equiv.swap j k) (fun _ => false) (fun r => decide (r = j))
  rwa [diag_P_headTurn j k hjk] at this

theorem rearr_one (o : Outs n) : rearr 1 (fun _ => false) o = o := by
  funext p
  simp [rearr]

theorem rearr_comp (π π' : Equiv.Perm (Fin n × Bool)) (s s' : Fin n × Bool → Bool) (o : Outs n) :
    rearr π s (rearr π' s' o) = rearr (π.trans π') (fun p => xor (s' (π p)) (s p)) o := by
  funext p
  simp [rearr]

/-- 3. Every run of the ends' moves is such a step. -/
theorem every_run_is_a_C1_step (w : List (RMove n)) : Realises (ract w) := by
  induction w with
  | nil =>
    refine ⟨1, fun _ => false, fun o => ?_, fun o => ?_⟩
    · rw [rearr_one, rearr_one]
    · rw [rearr_one]; simp [ract]
  | cons m w ih =>
    obtain ⟨π, s, hr, hp⟩ := every_move_is_a_C1_step m
    obtain ⟨π', s', hr', hp'⟩ := ih
    refine ⟨π.trans π', fun p => xor (s' (π p)) (s p), fun o => ?_, fun o => ?_⟩
    · rw [← rearr_comp, ← rearr_comp, hr', hr]
    · rw [← rearr_comp, hp, hp', ract, Matrix.mulVec_mulVec]

/-- 4. Control: one ring's mark 7 turned over, nothing moved, does not respect the common knock. -/
theorem the_mirror_is_no_C1_step (r0 : Fin n) :
    ¬ Respects (rearr (1 : Equiv.Perm (Fin n × Bool)) (fun p => decide (p = (r0, true)))) := by
  intro h
  have := congrFun (h (fun _ => false)) (r0, false)
  simp [rearr, cknock] at this

end APFSib.MobiusOccupant.ContextHoldReach
