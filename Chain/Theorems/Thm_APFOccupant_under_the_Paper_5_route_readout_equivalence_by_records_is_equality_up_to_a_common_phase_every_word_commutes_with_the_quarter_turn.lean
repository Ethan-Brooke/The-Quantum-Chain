/-
APF Foundation Ledger — theorem node DRAFT (Sib, side pass 16, 2026-12-09; carried into the master tree by the builder,
 2026-12-09 21:55; not gated, not reviewed). The code below this header is hers.
name: APFOccupant_under_the_Paper_5_route_readout_equivalence_by_records_is_equality_up_to_a_common_phase_every_word_commutes_with_the_quarter_turn
title: Under Paper 5's route, readout equivalence by records is equality up to a common phase, and every word
 commutes with the quarter turn
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's side pass 16 (package sha256 79d526c4dc112c4aa5220921cc24fc584586a00ad6c7948d7dbc6055a0cb041e; theorem file sha256 0f895afe13aec7f5da9a3b6f317091648b3f66a7526379506a33ca291d10bb51).
 Carried on the author to this seat, 2026-12-09 21:47 Pacific: "Proceed" (MSG sib 295 asks this seat for a second
 seat). Under record 153 (the K2 readout follows Paper 5's route).
status: PROVED (standard axioms).
statement: in words (Sib's). 1. On the chain, a one-ring knock and a ring exchange move a held family's number by
 knockL and permL. 2. Every run commutes with every Gaussian multiple, the common knock (times i) included. 3. Every
 run has a walk back that undoes it. 4. Every phase-blind record reads a and b alike exactly when a is a power of i
 times b. 5. Two runs are one by records, inside every prefix and suffix, exactly when one's action is a fixed power
 of i times the other's. 6. That is a congruence. 7. The common knock is one with no move by records.
note: Sib's note: the readout quotient is the runs up to a common phase, the projective classes; the complex unit is
 not in it and is carried as the quarter turn, which every run commutes with (clause 23, piece 7, at one place).
 Not shown: that kept records are exactly the phase-blind ones; K2's linear structure; the moves themselves (record
 144's second half, and an exchange of rings that is not ruled). Carried: the code is hers, unchanged but for its
 definitions (moved to Def_APFOccupant_UnderPaper5sRouteTheNumberAsAGaussianModuleTheRingMovesAsLinearMapsARunsActionWalkingBackAPhaseBlindRecordAndReadoutEquivalenceByRecords) and one linter option set.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_UnderPaper5sRouteTheNumberAsAGaussianModuleTheRingMovesAsLinearMapsARunsActionWalkingBackAPhaseBlindRecordAndReadoutEquivalenceByRecords
import Theorems.Thm_APFOccupant_on_the_chains_own_contexts_of_n_held_rings_knocking_one_ring_and_exchanging_rings_act_on_the_places_number_as_matrices_that_generate_every_complex_map

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace APFOccupant.Records

open APFOccupant.AnyRings APFOccupant.RingWords APFPaper5.K1.SideAndRing

variable {n : ℕ}

lemma iG_pow_four : iG ^ 4 = 1 := by decide

theorem act_append (w w' : Word n) : act (w ++ w') = (act w).comp (act w') := by
  induction w with
  | nil => simp [act]
  | cons m w ih => simp [act, ih, LinearMap.comp_assoc]

/-- **1.** On the chain's own objects. -/
theorem on_the_chain_knock (k : Fin n) (fam : FamilyN n) (hs : ∀ c ∈ fam, held (c k)) :
    numN (tallyN (fam.map (knockAtCtx k))) = moveL (.knock k) (numN (tallyN fam)) := by
  rw [tallyN_knockAt k fam hs, numN_knockedAt]; rfl

theorem on_the_chain_perm (σ : Equiv.Perm (Fin n)) (fam : FamilyN n) :
    numN (tallyN (fam.map (permCtx σ))) = moveL (.perm σ) (numN (tallyN fam)) := by
  rw [tallyN_perm, numN_perm]; rfl

/-- **2.** Every run commutes with every Gaussian multiple; with `c = i`, with the common knock. -/
theorem act_commutes_with_the_quarter_turn (w : Word n) (x : X n) : act w (iG • x) = iG • act w x :=
  (act w).map_smul iG x

/-- The common knock: every entry times `i`. -/
theorem the_common_knock_is_times_i (x : X n) :
    act ((List.finRange n).map Move.knock) x = iG • x := by
  have key : ∀ (l : List (Fin n)), l.Nodup → ∀ x : X n,
      act (l.map Move.knock) x = fun j => if j ∈ l then iG * x j else x j := by
    intro l
    induction l with
    | nil => intro _ x; funext j; simp [act]
    | cons k l ih =>
      intro hnd x
      rw [List.nodup_cons] at hnd
      funext j
      simp only [List.map_cons, act, LinearMap.comp_apply, ih hnd.2 x, moveL, knockL,
        LinearMap.coe_mk, AddHom.coe_mk, List.mem_cons]
      by_cases hj : j = k
      · subst hj; simp [hnd.1]
      · simp [Function.update_of_ne hj, hj]
  rw [key _ (List.nodup_finRange n)]
  funext j; simp

lemma undo_comp (m : Move n) : (act (undo m)).comp (moveL m) = LinearMap.id := by
  cases m with
  | knock k =>
    apply LinearMap.ext; intro x; funext j
    by_cases h : j = k
    · subst h
      simp [undo, act, moveL, knockL]
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      have : iG * iG * iG * iG = 1 := by rw [← iG_pow_four]; ring
      rw [this, one_mul]
    · simp [undo, act, moveL, knockL, Function.update_of_ne h]
  | perm σ =>
    apply LinearMap.ext; intro x; funext j
    simp [undo, act, moveL, permL, LinearMap.funLeft_apply]

theorem walkBack_undoes (w : Word n) : (act (walkBack w ++ w)) = LinearMap.id := by
  induction w with
  | nil => simp [walkBack, act]
  | cons m w ih =>
    have : walkBack (m :: w) ++ m :: w = walkBack w ++ (undo m ++ [m]) ++ w := by
      simp [walkBack, List.append_assoc]
    have hm : act (undo m ++ [m]) = LinearMap.id := by
      rw [act_append]; simpa [act] using undo_comp m
    rw [this, act_append (walkBack w ++ (undo m ++ [m])) w, act_append (walkBack w) (undo m ++ [m]), hm,
      LinearMap.comp_id, ← act_append, ih]

/-! ### Records -/

/-- **4.** Every phase-blind record reads `a` and `b` alike exactly when `a` is a power of `i` times `b`. -/
theorem records_agree_iff (a b : X n) :
    (∀ r, PhaseRecord r → (r a ↔ r b)) ↔ ∃ k : ℕ, a = iG ^ k • b := by
  constructor
  · intro h
    have hr : PhaseRecord (fun y => ∃ k : ℕ, y = iG ^ k • b) := by
      intro y; constructor
      · rintro ⟨k, hk⟩
        refine ⟨k + 3, ?_⟩
        have : y = iG ^ 3 • (iG • y) := by
          rw [smul_smul, ← pow_succ, show (3 + 1 : ℕ) = 4 from rfl, iG_pow_four, one_smul]
        rw [this, hk, smul_smul, ← pow_add, add_comm]
      · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [hk, smul_smul, ← pow_succ']⟩
    exact (h _ hr).2 ⟨0, by simp⟩
  · rintro ⟨k, rfl⟩ r hr
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← smul_smul, hr]; exact ih

/-- A linear map that sends every number to a power of `i` times itself is one power of `i` times the identity. -/
lemma uniform_phase (L : X n →ₗ[GaussianInt] X n) (h : ∀ x, ∃ k : ℕ, L x = iG ^ k • x) :
    ∃ k : ℕ, ∀ x, L x = iG ^ k • x := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; exact ⟨0, fun x => funext fun j => j.elim0⟩
  set j0 : Fin n := ⟨0, hn⟩
  obtain ⟨k0, hk0⟩ := h (Pi.single j0 1)
  refine ⟨k0, fun x => ?_⟩
  -- each basis vector has the phase of j0
  have hbasis : ∀ j, L (Pi.single j 1) = iG ^ k0 • Pi.single j 1 := by
    intro j
    by_cases hj : j = j0
    · subst hj; exact hk0
    obtain ⟨kj, hkj⟩ := h (Pi.single j 1)
    obtain ⟨ks, hks⟩ := h (Pi.single j 1 + Pi.single j0 1)
    rw [map_add, hkj, hk0, smul_add] at hks
    have e1 := congrFun hks j
    have e2 := congrFun hks j0
    simp [Pi.single_apply, hj, Ne.symm hj] at e1 e2
    rw [hkj, e1, ← e2]
  have hx : x = ∑ j, x j • Pi.single j (1 : GaussianInt) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hx, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, hbasis, smul_comm]

/-- **5.** Two runs are one by records exactly when their actions differ by one common phase. -/
theorem readoutEqR_iff (w w' : Word n) :
    ReadoutEqR w w' ↔ ∃ k : ℕ, ∀ x, act w x = iG ^ k • act w' x := by
  constructor
  · intro h
    -- with the walk back of w' as suffix, w' is undone
    have hpt : ∀ x, ∃ k : ℕ, act (walkBack w' ++ w) x = iG ^ k • x := by
      intro x
      have := (records_agree_iff (act (walkBack w' ++ w ++ []) x) (act (walkBack w' ++ w' ++ []) x)).1
        (fun r hr => h (walkBack w') [] x r hr)
      simpa [walkBack_undoes] using this
    obtain ⟨k, hk⟩ := uniform_phase _ hpt
    refine ⟨k, fun x => ?_⟩
    -- act w = act w' ∘ act (walkBack w' ++ w)
    have hinv : act (w' ++ walkBack w') = LinearMap.id := by
      -- a right inverse from the left one, since act w' is a bijection of the finite-free module:
      -- undo w' on the left, then use walkBack_undoes for walkBack w'
      have h1 := walkBack_undoes (walkBack w')
      have h2 := walkBack_undoes w'
      -- act (walkBack (walkBack w')) is a left inverse of act (walkBack w'), and act w' is a right one... compute
      calc act (w' ++ walkBack w')
          = (act (walkBack (walkBack w') ++ walkBack w')).comp (act (w' ++ walkBack w')) := by
            rw [h1, LinearMap.id_comp]
        _ = (act (walkBack (walkBack w'))).comp ((act (walkBack w' ++ w')).comp (act (walkBack w'))) := by
            simp only [act_append, LinearMap.comp_assoc]
        _ = LinearMap.id := by rw [h2, LinearMap.id_comp, ← act_append, h1]
    have : act w x = act w' (act (walkBack w' ++ w) x) := by
      rw [← LinearMap.comp_apply, ← act_append, ← List.append_assoc, act_append (w' ++ walkBack w'), hinv,
        LinearMap.id_comp]
    rw [this, hk, map_smul]
  · rintro ⟨k, hk⟩ s p x r hr
    have : act (s ++ w ++ p) x = iG ^ k • act (s ++ w' ++ p) x := by
      simp only [act_append, LinearMap.comp_apply, hk, map_smul]
    rw [this]
    exact (records_agree_iff _ _).2 ⟨k, rfl⟩ r hr

/-- **6.** It is a congruence. -/
theorem readoutEqR_congr {w w' : Word n} (h : ReadoutEqR w w') (s p : Word n) :
    ReadoutEqR (s ++ w ++ p) (s ++ w' ++ p) := by
  rw [readoutEqR_iff] at *
  obtain ⟨k, hk⟩ := h
  exact ⟨k, fun x => by simp only [act_append, LinearMap.comp_apply, hk, map_smul]⟩

/-- **7.** The common knock is one with no move by records. -/
theorem the_common_knock_is_no_move_by_records : ReadoutEqR ((List.finRange n).map Move.knock) [] := by
  rw [readoutEqR_iff]
  exact ⟨1, fun x => by rw [the_common_knock_is_times_i]; simp [act]⟩

end APFOccupant.Records
