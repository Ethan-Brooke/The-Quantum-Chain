/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_with_its_slots_exact_every_leaf_of_the_cnot_tree_after_the_helper_at_both_sides_is_a_multiple_of_cnot_with_the_helper_returned_and_the_squares_sum_to_one
title: With its slots exact, every leaf of the CNOT tree, after the helper at both sides, is a multiple of CNOT with
 the helper returned, and the multiples' squares sum to one; and the CNOT identity in stages, with no option
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder's MSG_283 (09:00): the CNOT tree with its turns, corrections and return as slots, and the exact
 statement he asked for, every leaf l giving leafK8 · E = c_l • (E · CN) with the sum of the |c_l|² one, E the helper
 put at both sides; and his gate point on the heartbeat option (MATCHED_READING of 08:45, row 180). This seat's meeting
 world (row 181) and its CNOT tree Def, filed with this file. The builder's `APFOne.Universal.cnot` (row 179).
status: THEOREMS, on any one world, of the slots' exact matrices as hypotheses.
statement:
 1. leaf_step, leaf_graft, leaf_ite, leaf_done, leaf_ite_done: a leaf of a step, of a graft (with where the first
    tree's leaf ends), and of a tree a condition chooses.
 2. meet01_kron, meet12_kron, HH, HZH, turn_conj: a meeting is half of one plus or minus the sign turns on its two
    numbers; the unscaled turns of 1 and 2 to the second basis around the meeting of 1 and 2 are twice one plus or
    minus the exchanges on both.
 3. corr0, corr2, corrC, readE, e1, rpp, cnot_kron, core4: the corrections pass the helper's start; between the
    helper's start and its reading at side m the two parity readings leave four Kronecker terms; with the corrections
    they are plus or minus twice CNOT over the root of two.
 4. chain: along one path, each slot its exact matrix, the product after the helper's start is plus or minus the root
    of two times the helper's start after CNOT.
 5. every_leaf_of_the_cnot_tree_is_a_multiple_of_cnot_after_the_helpers_start, and
    the_cnot_tree_gives_cnot_on_the_two_carriers_with_the_helper_returned_to_both_sides: where each slot's every leaf
    is a multiple of its exact matrix (each turn of the helper toward the reading's axis, with the reading where it
    ends and the return after it, a multiple of the helper read at the branch's side and put back at both sides),
    every leaf of the CNOT tree after helperIn is c_l • (helperIn * cnot), and the sum of the normSq c_l is one.
 6. cnot_from_two_parity_readings_and_a_helper_in_stages: the statement of row 180's CNOT identity, unchanged, proved
    through core4 with no heartbeat option.
note: The hypotheses are the slots' exact matrices. In the one world the turns and the return are approached, not
 exact (row 173); the reading is the world's x-reading, exact on its axis. Carrying nearness through the slots is
 U2's, the builder's. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheCNOTTreeOfTheWorldOfTwoPairsWithMeetingsTwoMeetingsTurnsAReadingOfTheHelperItsReturnAndTheSteeredCorrectionsAsSlots
import Theorems.Thm_APFSib_the_world_of_two_pairs_with_meetings_has_complete_instruments_its_process_trees_give_the_carriers_maps_summing_to_one_and_act_on_the_joint_through_them
import Definitions.Def_APFOne_TwoCarriersTheControlledTurnTheExchangeOnTheSecondControlledByTheFirstTheTwoLevelTurnsAndTheGatesOfLocalTurnsAndTheExchange
import Definitions.Def_APFSib_TheSteeringLimitApproachableEffectsOfOneWayAtAPlaceAndTheLawsOfATurnAReadingAndAQuarterTurn

set_option autoImplicit false

open Matrix APFSib.Fragment APFSib.Steering APFSib.MeetWorld APFSib.MeetWorldThm APFSib.MeetCNOT

local notation "Zd" => (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)
local notation "Hd" => (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℂ)
local notation "Xd" => APFOne.Universal.Xm

namespace APFSib.MeetCNOTThm

section Leaves

variable {J : Type} {B : J → Type} {isem : ∀ s, B s → Inst8 J}

/-- A step's leaf: a leaf of one branch's tree after that branch's map. -/
theorem leaf_step (s : J) (b : B s) (child : (j : Fin (isem s b).n) → Tree8 B isem ((isem s b).next j))
    (l : Fin (leafN8 (Tree8.step s b child))) :
    ∃ (j : Fin (isem s b).n) (l' : Fin (leafN8 (child j))),
      leafK8 (Tree8.step s b child) l = leafK8 (child j) l' * (isem s b).K j :=
  ⟨_, _, rfl⟩

/-- A grafted tree's leaf: a leaf of the tree set at the end of a leaf of the first tree, after the map along it. -/
theorem leaf_graft {s : J} (t : Tree8 B isem s) (k : ∀ s', Tree8 B isem s') (l : Fin (leafN8 (graft8 t k))) :
    ∃ (s' : J) (l2 : Fin (leafN8 (k s'))) (A0 : M8), (∃ l1, leafK8 t l1 = A0 ∧ leafEnd8 t l1 = s') ∧
      leafK8 (graft8 t k) l = leafK8 (k s') l2 * A0 := by
  induction t with
  | done s => exact ⟨s, l, 1, ⟨⟨0, Nat.one_pos⟩, rfl, rfl⟩, (Matrix.mul_one _).symm⟩
  | step s b child ih =>
    obtain ⟨j, l', hl⟩ := leaf_step s b (fun j => graft8 (child j) k) l
    obtain ⟨s', l2, A0, ⟨l1, hl1, he1⟩, h⟩ := ih j l'
    refine ⟨s', l2, A0 * (isem s b).K j,
      ⟨finSigmaFinEquiv (n := fun j => leafN8 (child j)) ⟨j, l1⟩, ?_, ?_⟩, ?_⟩
    · show leafK8 (child ((finSigmaFinEquiv (n := fun j => leafN8 (child j))).symm
          (finSigmaFinEquiv ⟨j, l1⟩)).1) _ * _ = _
      rw [Equiv.symm_apply_apply]
      exact congrArg (· * (isem s b).K j) hl1
    · show leafEnd8 (child ((finSigmaFinEquiv (n := fun j => leafN8 (child j))).symm
          (finSigmaFinEquiv ⟨j, l1⟩)).1) _ = _
      rw [Equiv.symm_apply_apply]
      exact he1
    · rw [← Matrix.mul_assoc, ← h]
      exact hl

end Leaves

section Algebra

variable {a b c d : Type}

theorem kron_smul_left (x : ℂ) (A : Matrix a b ℂ) (B : Matrix c d ℂ) :
    APFTarget.kron (x • A) B = x • APFTarget.kron A B := by
  ext p q
  simp only [APFTarget.kron, Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem kron_smul_right (x : ℂ) (A : Matrix a b ℂ) (B : Matrix c d ℂ) :
    APFTarget.kron A (x • B) = x • APFTarget.kron A B := by
  ext p q
  simp only [APFTarget.kron, Matrix.smul_apply, smul_eq_mul]
  ring

theorem kron_add_left (A A' : Matrix a b ℂ) (B : Matrix c d ℂ) :
    APFTarget.kron (A + A') B = APFTarget.kron A B + APFTarget.kron A' B := by
  ext p q
  simp only [APFTarget.kron, Matrix.add_apply, add_mul]

theorem kron_add_right (A : Matrix a b ℂ) (B B' : Matrix c d ℂ) :
    APFTarget.kron A (B + B') = APFTarget.kron A B + APFTarget.kron A B' := by
  ext p q
  simp only [APFTarget.kron, Matrix.add_apply, mul_add]

theorem meet01_kron (b : Bool) : meetK 0 1 b =
    (1 / 2 : ℂ) • (1 + (if b then (1 : ℂ) else -1) • APFTarget.kron (APFTarget.kron Zd Zd) (1 : M2)) := by
  ext ⟨⟨x, y⟩, z⟩ ⟨⟨x', y'⟩, z'⟩
  cases b <;> fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases x' <;> fin_cases y' <;> fin_cases z' <;>
    simp [meetK, side, APFTarget.kron] <;> norm_num

theorem meet12_kron (b : Bool) : meetK 1 2 b =
    (1 / 2 : ℂ) • (1 + (if b then (1 : ℂ) else -1) • APFTarget.kron (APFTarget.kron (1 : M2) Zd) Zd) := by
  ext ⟨⟨x, y⟩, z⟩ ⟨⟨x', y'⟩, z'⟩
  cases b <;> fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases x' <;> fin_cases y' <;> fin_cases z' <;>
    simp [meetK, side, APFTarget.kron] <;> norm_num

theorem HH : Hd * Hd = (2 : ℂ) • (1 : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem HZH : Hd * Zd * Hd = (2 : ℂ) • Xd := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, APFOne.Universal.Xm] <;> norm_num

/-- The two turns on the helper and the second carrier, around the meeting of the two, are twice the parity reading
in the second basis, unscaled. -/
theorem turn_conj (b : Bool) :
    (onWay 2 Hd * onWay 1 Hd) * meetK 1 2 b * (onWay 2 Hd * onWay 1 Hd) =
      (2 : ℂ) • (1 + (if b then (1 : ℂ) else -1) • APFTarget.kron (APFTarget.kron (1 : M2) Xd) Xd) := by
  have hT : onWay 2 Hd * onWay 1 Hd = APFTarget.kron (APFTarget.kron (1 : M2) Hd) Hd := by
    rw [onWay_two, onWay_one_way, kron_mul, kron_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  have hTT : APFTarget.kron (APFTarget.kron (1 : M2) Hd) Hd * APFTarget.kron (APFTarget.kron (1 : M2) Hd) Hd =
      (4 : ℂ) • (1 : M8) := by
    rw [kron_mul, kron_mul, HH, Matrix.one_mul]
    simp only [kron_smul_left, kron_smul_right, kron_one, smul_smul]
    norm_num
  have hTZT : APFTarget.kron (APFTarget.kron (1 : M2) Hd) Hd * APFTarget.kron (APFTarget.kron (1 : M2) Zd) Zd *
      APFTarget.kron (APFTarget.kron (1 : M2) Hd) Hd =
      (4 : ℂ) • APFTarget.kron (APFTarget.kron (1 : M2) Xd) Xd := by
    rw [kron_mul, kron_mul, kron_mul, kron_mul, HZH, Matrix.one_mul, Matrix.one_mul]
    simp only [kron_smul_left, kron_smul_right, smul_smul]
    norm_num
  rw [hT, meet12_kron, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, hTT, hTZT, smul_add, smul_smul, smul_smul, smul_add, smul_smul, smul_comm]
  norm_num

/-- A correction on the first carrier passes the helper's start. -/
theorem corr0 (K : M2) : onWay 0 K * helperIn = helperIn * APFTarget.kron K (1 : M2) := by
  ext ⟨⟨x, y⟩, z⟩ ⟨c, t⟩
  fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases c <;> fin_cases t <;>
    simp [onWay, side, helperIn, APFTarget.kron, Matrix.mul_apply, Fintype.sum_prod_type, Fin.forall_fin_succ] <;>
    ring

/-- A correction on the second carrier passes the helper's start. -/
theorem corr2 (K : M2) : onWay 2 K * helperIn = helperIn * APFTarget.kron (1 : M2) K := by
  ext ⟨⟨x, y⟩, z⟩ ⟨c, t⟩
  fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases c <;> fin_cases t <;>
    simp [onWay, side, helperIn, APFTarget.kron, Matrix.mul_apply, Fintype.sum_prod_type, Fin.forall_fin_succ] <;>
    ring

/-- Between the helper's start and its reading at side m, a product of three acts as the product of its outer two,
times what its middle leaves of the helper's two sides read at m. -/
theorem readE (m : Fin 2) (P Q R : M2) :
    readHelper m * APFTarget.kron (APFTarget.kron P Q) R * helperIn =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (Q m 0 + Q m 1)) • APFTarget.kron P R := by
  ext ⟨c, t⟩ ⟨c', t'⟩
  fin_cases m <;> fin_cases c <;> fin_cases t <;> fin_cases c' <;> fin_cases t' <;>
    simp [readHelper, helperIn, APFTarget.kron, Matrix.mul_apply, Fintype.sum_prod_type] <;> ring

theorem e1 (b1 b2 : Bool) :
    ((1 : M8) + (if b2 then (1 : ℂ) else -1) • APFTarget.kron (APFTarget.kron (1 : M2) Xd) Xd) *
      (1 + (if b1 then (1 : ℂ) else -1) • APFTarget.kron (APFTarget.kron Zd Zd) (1 : M2)) =
      APFTarget.kron (APFTarget.kron (1 : M2) (1 : M2)) (1 : M2) +
        (if b1 then (1 : ℂ) else -1) • APFTarget.kron (APFTarget.kron Zd Zd) (1 : M2) +
        (if b2 then (1 : ℂ) else -1) • APFTarget.kron (APFTarget.kron (1 : M2) Xd) Xd +
        ((if b2 then (1 : ℂ) else -1) * (if b1 then (1 : ℂ) else -1)) •
          APFTarget.kron (APFTarget.kron Zd (Xd * Zd)) Xd := by
  rw [kron_one, kron_one]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    kron_mul]
  module

/-- Between the helper's start and its reading at side m, the two parity readings, unscaled, leave four terms. -/
theorem rpp (b1 b2 : Bool) (m : Fin 2) :
    readHelper m * (1 + (if b2 then (1 : ℂ) else -1) • APFTarget.kron (APFTarget.kron (1 : M2) Xd) Xd) *
        (1 + (if b1 then (1 : ℂ) else -1) • APFTarget.kron (APFTarget.kron Zd Zd) (1 : M2)) * helperIn =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (((1 : M2) m 0 + (1 : M2) m 1) • APFTarget.kron (1 : M2) (1 : M2) +
        ((if b1 then (1 : ℂ) else -1) * (Zd m 0 + Zd m 1)) • APFTarget.kron Zd (1 : M2) +
        ((if b2 then (1 : ℂ) else -1) * (Xd m 0 + Xd m 1)) • APFTarget.kron (1 : M2) Xd +
        ((if b2 then (1 : ℂ) else -1) * (if b1 then (1 : ℂ) else -1) * ((Xd * Zd) m 0 + (Xd * Zd) m 1)) •
          APFTarget.kron Zd Xd) := by
  rw [Matrix.mul_assoc (readHelper m), e1]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, readE]
  module

theorem cnot_kron : APFOne.Universal.cnot = (1 / 2 : ℂ) • (APFTarget.kron (1 : M2) (1 : M2) +
    APFTarget.kron Zd (1 : M2) + APFTarget.kron (1 : M2) Xd - APFTarget.kron Zd Xd) := by
  ext ⟨c, t⟩ ⟨c', t'⟩
  fin_cases c <;> fin_cases t <;> fin_cases c' <;> fin_cases t' <;>
    simp [APFTarget.kron, APFOne.Universal.cnot, APFOne.Universal.ctrl, APFOne.Universal.P0, APFOne.Universal.P1,
      APFOne.Universal.Xm] <;> norm_num

theorem dec10 : decide ((1 : Fin 2) = 0) = false := rfl

theorem ZZ1 : Zd * Zd = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem XX1 : Xd * Xd = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, APFOne.Universal.Xm]

/-- The two parity readings, unscaled, the first in the first basis and the second in the second, between the
helper's start and its reading at side m, and then the corrections: plus or minus twice CNOT, over the root of two. -/
theorem core4 (b1 b2 : Bool) (m : Fin 2) :
    APFTarget.kron (if b2 then (1 : M2) else Zd) (if b1 = decide (m = 0) then (1 : M2) else Xd) *
      (readHelper m * (1 + (if b2 then (1 : ℂ) else -1) • APFTarget.kron (APFTarget.kron (1 : M2) Xd) Xd) *
        (1 + (if b1 then (1 : ℂ) else -1) • APFTarget.kron (APFTarget.kron Zd Zd) (1 : M2)) * helperIn) =
      ((if b2 = false ∧ b1 ≠ decide (m = 0) then (-2 : ℂ) else 2) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
        APFOne.Universal.cnot := by
  rw [rpp, cnot_kron]
  simp only [Matrix.mul_add, Matrix.mul_smul, kron_mul, Matrix.mul_one]
  cases b1 <;> cases b2 <;> fin_cases m <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, reduceIte, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      decide_true, dec10, ZZ1, XX1, Matrix.one_mul] <;>
    norm_num [Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two, APFOne.Universal.Xm] <;>
    module

/-- The steered corrections pass the helper's start as the corrections on the two carriers. -/
theorem corrC (b1 b2 : Bool) (m : Fin 2) :
    (if b1 = decide (m = 0) then (1 : M8) else onWay 2 Xd) * (if b2 then (1 : M8) else onWay 0 Zd) * helperIn =
      helperIn * APFTarget.kron (if b2 then (1 : M2) else Zd) (if b1 = decide (m = 0) then (1 : M2) else Xd) := by
  split_ifs
  · rw [Matrix.one_mul, Matrix.one_mul, kron_one, Matrix.mul_one]
  · rw [Matrix.one_mul, corr0]
  · rw [Matrix.mul_one, corr2]
  · rw [Matrix.mul_assoc, corr0, ← Matrix.mul_assoc, corr2, Matrix.mul_assoc, kron_mul, Matrix.one_mul,
      Matrix.mul_one]

/-- Along one path of the CNOT tree, each slot its exact matrix: the two meetings, the turns around the second, the
helper read at side m and returned to both sides, and the steered corrections, after the helper's start, are plus or
minus the root of two times the helper's start after CNOT. -/
theorem chain (b1 b2 : Bool) (m : Fin 2) :
    (if b1 = decide (m = 0) then (1 : M8) else onWay 2 Xd) * (if b2 then (1 : M8) else onWay 0 Zd) *
        (helperIn * readHelper m) * (onWay 2 Hd * onWay 1 Hd) * meetK 1 2 b2 * (onWay 2 Hd * onWay 1 Hd) *
        meetK 0 1 b1 * helperIn =
      ((if b2 = false ∧ b1 ≠ decide (m = 0) then (-2 : ℂ) else 2) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
        (helperIn * APFOne.Universal.cnot) := by
  calc _ = ((if b1 = decide (m = 0) then (1 : M8) else onWay 2 Xd) * (if b2 then (1 : M8) else onWay 0 Zd) *
          helperIn) * (readHelper m * (((onWay 2 Hd * onWay 1 Hd) * meetK 1 2 b2 * (onWay 2 Hd * onWay 1 Hd)) *
          meetK 0 1 b1 * helperIn)) := by
        simp only [Matrix.mul_assoc]
    _ = (helperIn * APFTarget.kron (if b2 then (1 : M2) else Zd) (if b1 = decide (m = 0) then (1 : M2) else Xd)) *
          (readHelper m * (((2 : ℂ) • (1 + (if b2 then (1 : ℂ) else -1) •
            APFTarget.kron (APFTarget.kron (1 : M2) Xd) Xd)) * ((1 / 2 : ℂ) • (1 + (if b1 then (1 : ℂ) else -1) •
            APFTarget.kron (APFTarget.kron Zd Zd) (1 : M2))) * helperIn)) := by
        rw [corrC, turn_conj, meet01_kron]
    _ = helperIn * (APFTarget.kron (if b2 then (1 : M2) else Zd) (if b1 = decide (m = 0) then (1 : M2) else Xd) *
          (readHelper m * (1 + (if b2 then (1 : ℂ) else -1) • APFTarget.kron (APFTarget.kron (1 : M2) Xd) Xd) *
            (1 + (if b1 then (1 : ℂ) else -1) • APFTarget.kron (APFTarget.kron Zd Zd) (1 : M2)) * helperIn)) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        norm_num
    _ = _ := by rw [core4, Matrix.mul_smul]

theorem cnot_unitary : (APFOne.Universal.cnot)ᴴ * APFOne.Universal.cnot = 1 := by
  ext ⟨c, t⟩ ⟨c', t'⟩
  fin_cases c <;> fin_cases t <;> fin_cases c' <;> fin_cases t' <;>
    simp [APFTarget.kron, APFOne.Universal.cnot, APFOne.Universal.ctrl, APFOne.Universal.P0, APFOne.Universal.P1,
      APFOne.Universal.Xm, Matrix.mul_apply, Fintype.sum_prod_type]

end Algebra

section Tree

variable {J : Type} {B : J → Type} {isem : ∀ s, B s → Inst8 J}

/-- A leaf of a tree chosen by a condition is a leaf of the tree chosen. -/
theorem leaf_ite (p : Prop) [Decidable p] {s : J} (t u : Tree8 B isem s) (l : Fin (leafN8 (if p then t else u))) :
    (p ∧ ∃ l', leafK8 (if p then t else u) l = leafK8 t l') ∨
      (¬p ∧ ∃ l', leafK8 (if p then t else u) l = leafK8 u l') := by
  by_cases hp : p
  · left
    refine ⟨hp, ?_⟩
    revert l
    rw [if_pos hp]
    exact fun l => ⟨l, rfl⟩
  · right
    refine ⟨hp, ?_⟩
    revert l
    rw [if_neg hp]
    exact fun l => ⟨l, rfl⟩

/-- A leaf of a tree that is done is the unit. -/
theorem leaf_done (s : J) (l : Fin (leafN8 (Tree8.done (B := B) (isem := isem) s))) :
    leafK8 (Tree8.done (B := B) (isem := isem) s) l = 1 := rfl

/-- Where every leaf of a tree that a condition may choose is a multiple of M, every leaf of the tree chosen by the
condition, or of done, is a multiple of the matrix chosen. -/
theorem leaf_ite_done (p : Prop) [Decidable p] {s : J} (u : Tree8 B isem s) (M : M8)
    (hu : ∀ l, ∃ c : ℂ, leafK8 u l = c • M) (l : Fin (leafN8 (if p then Tree8.done s else u))) :
    ∃ c : ℂ, leafK8 (if p then Tree8.done s else u) l = c • (if p then (1 : M8) else M) := by
  rcases leaf_ite p (Tree8.done s) u l with ⟨hp, l', h⟩ | ⟨hp, l', h⟩
  · exact ⟨1, by rw [h, leaf_done, if_pos hp, one_smul]⟩
  · obtain ⟨c, hc⟩ := hu l'
    exact ⟨c, by rw [h, hc, if_neg hp]⟩

end Tree

section CNOT

variable {S : Type} {A : S → Type}

theorem every_leaf_of_the_cnot_tree_is_a_multiple_of_cnot_after_the_helpers_start (sem : ∀ s, A s → Inst S)
    (turn : Fin 3 → ∀ s, Tree8 (JAct A) (jsem sem) s) (pre : ∀ s, Tree8 (JAct A) (jsem sem) s)
    (rd : ∀ s, JAct A s) (rdSide : ∀ s, Fin (jsem sem s (rd s)).n → Fin 2)
    (ret : ∀ s (j : Fin (jsem sem s (rd s)).n), Tree8 (JAct A) (jsem sem) ((jsem sem s (rd s)).next j))
    (flipZ flipX : ∀ s, Tree8 (JAct A) (jsem sem) s)
    (h1 : ∀ s l, ∃ c : ℂ, leafK8 (turn 1 s) l = c • onWay 1 Hd)
    (h2 : ∀ s l, ∃ c : ℂ, leafK8 (turn 2 s) l = c • onWay 2 Hd)
    (hret : ∀ s (l0 : Fin (leafN8 (pre s))) (j : Fin (jsem sem (leafEnd8 (pre s) l0) (rd (leafEnd8 (pre s) l0))).n)
      (l : Fin (leafN8 (ret (leafEnd8 (pre s) l0) j))), ∃ c : ℂ,
      leafK8 (ret (leafEnd8 (pre s) l0) j) l * (jsem sem (leafEnd8 (pre s) l0) (rd (leafEnd8 (pre s) l0))).K j *
        leafK8 (pre s) l0 = c • (helperIn * readHelper (rdSide (leafEnd8 (pre s) l0) j)))
    (hZ : ∀ s l, ∃ c : ℂ, leafK8 (flipZ s) l = c • onWay 0 Zd)
    (hX : ∀ s l, ∃ c : ℂ, leafK8 (flipX s) l = c • onWay 2 Xd)
    (s0 : Fin 3 → S) (l : Fin (leafN8 (cnotTree sem turn pre rd rdSide ret flipZ flipX s0))) :
    ∃ c : ℂ, leafK8 (cnotTree sem turn pre rd rdSide ret flipZ flipX s0) l * helperIn =
      c • (helperIn * APFOne.Universal.cnot) := by
  obtain ⟨k1, l1, e1⟩ := leaf_step _ _ _ l
  obtain ⟨s1, l2, A1, ⟨l1', hA1, -⟩, e2⟩ := leaf_graft _ _ l1
  obtain ⟨s2, l3, A2, ⟨l2', hA2, -⟩, e3⟩ := leaf_graft _ _ l2
  obtain ⟨k2, l4, e4⟩ := leaf_step _ _ _ l3
  obtain ⟨s3, l5, A3, ⟨l3', hA3, -⟩, e5⟩ := leaf_graft _ _ l4
  obtain ⟨s4, l6, A4, ⟨l4', hA4, -⟩, e6⟩ := leaf_graft _ _ l5
  obtain ⟨s5, l7, A7, ⟨l7', hA7, hend⟩, e7⟩ := leaf_graft _ _ l6
  subst hend
  obtain ⟨j, l8, e8⟩ := leaf_step _ _ _ l7
  obtain ⟨s6, l9, A5, ⟨l5', hA5, -⟩, e9⟩ := leaf_graft _ _ l8
  obtain ⟨s7, l10, A6, ⟨l6', hA6, -⟩, e10⟩ := leaf_graft _ _ l9
  change Fin 2 at k1 k2
  obtain ⟨c1, hc1⟩ := h1 s0 l1'
  obtain ⟨c2, hc2⟩ := h2 s1 l2'
  obtain ⟨c3, hc3⟩ := h1 s2 l3'
  obtain ⟨c4, hc4⟩ := h2 s3 l4'
  obtain ⟨c5, hc5⟩ := hret s4 l7' j l5'
  obtain ⟨c6, hc6⟩ := leaf_ite_done _ (flipZ s6) _ (hZ s6) l6'
  obtain ⟨c7, hc7⟩ := leaf_ite_done _ (flipX s7) _ (hX s7) l10
  have hA1' : A1 = c1 • onWay 1 Hd := hA1.symm.trans hc1
  have hA2' : A2 = c2 • onWay 2 Hd := hA2.symm.trans hc2
  have hA3' : A3 = c3 • onWay 1 Hd := hA3.symm.trans hc3
  have hA4' : A4 = c4 • onWay 2 Hd := hA4.symm.trans hc4
  have hA5' : A5 * (jsem sem (leafEnd8 (pre s4) l7') (rd (leafEnd8 (pre s4) l7'))).K j * A7 =
      c5 • (helperIn * readHelper (rdSide (leafEnd8 (pre s4) l7') j)) := by
    rw [← hA5, ← hA7]
    exact hc5
  have hA6' : A6 = c6 • (if k2 = 0 then (1 : M8) else onWay 0 Zd) := hA6.symm.trans hc6
  have hM01 : (jsem sem s0 (meet01 s0)).K k1 = meetK 0 1 (decide (k1 = 0)) := rfl
  have hM12 : (jsem sem s2 (meet12 s2)).K k2 = meetK 1 2 (decide (k2 = 0)) := rfl
  have hch := chain (decide (k1 = 0)) (decide (k2 = 0)) (rdSide (leafEnd8 (pre s4) l7') j)
  simp only [decide_eq_true_eq, Matrix.mul_assoc] at hch
  refine ⟨c7 * c6 * c5 * c4 * c3 * c2 * c1 *
    ((if decide (k2 = 0) = false ∧ decide (k1 = 0) ≠ decide (rdSide (leafEnd8 (pre s4) l7') j = 0) then (-2 : ℂ)
      else 2) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹), ?_⟩
  rw [show leafK8 (cnotTree sem turn pre rd rdSide ret flipZ flipX s0) l = _ from e1, e2, e3, e4, e5, e6, e7, e8,
    e9, e10, hc7, hA6', hA4', hA3', hA2', hA1', hM01, hM12]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc A5, ← Matrix.mul_assoc (A5 * _), hA5']
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, smul_smul]
  rw [hch, smul_smul]
  congr 1
  ring

/-- **The CNOT tree.** Let each turn slot's every leaf be a multiple of the unscaled turn to the second basis on its
number; each turn of the helper toward the reading's axis, with the reading where it ends and any leaf of the return
after it, a multiple of the helper read at the branch's side and put back at both sides; and each correction slot's
every leaf a multiple of the sign turn on the first carrier or the exchange on the second. Then every leaf of the
CNOT tree, after the helper's start at both sides, is a multiple of the helper's start after CNOT, and the multiples'
squared sizes sum to one. -/
theorem the_cnot_tree_gives_cnot_on_the_two_carriers_with_the_helper_returned_to_both_sides
    (sem : ∀ s, A s → Inst S)
    (turn : Fin 3 → ∀ s, Tree8 (JAct A) (jsem sem) s) (pre : ∀ s, Tree8 (JAct A) (jsem sem) s)
    (rd : ∀ s, JAct A s) (rdSide : ∀ s, Fin (jsem sem s (rd s)).n → Fin 2)
    (ret : ∀ s (j : Fin (jsem sem s (rd s)).n), Tree8 (JAct A) (jsem sem) ((jsem sem s (rd s)).next j))
    (flipZ flipX : ∀ s, Tree8 (JAct A) (jsem sem) s)
    (h1 : ∀ s l, ∃ c : ℂ, leafK8 (turn 1 s) l = c • onWay 1 Hd)
    (h2 : ∀ s l, ∃ c : ℂ, leafK8 (turn 2 s) l = c • onWay 2 Hd)
    (hret : ∀ s (l0 : Fin (leafN8 (pre s))) (j : Fin (jsem sem (leafEnd8 (pre s) l0) (rd (leafEnd8 (pre s) l0))).n)
      (l : Fin (leafN8 (ret (leafEnd8 (pre s) l0) j))), ∃ c : ℂ,
      leafK8 (ret (leafEnd8 (pre s) l0) j) l * (jsem sem (leafEnd8 (pre s) l0) (rd (leafEnd8 (pre s) l0))).K j *
        leafK8 (pre s) l0 = c • (helperIn * readHelper (rdSide (leafEnd8 (pre s) l0) j)))
    (hZ : ∀ s l, ∃ c : ℂ, leafK8 (flipZ s) l = c • onWay 0 Zd)
    (hX : ∀ s l, ∃ c : ℂ, leafK8 (flipX s) l = c • onWay 2 Xd)
    (s0 : Fin 3 → S) :
    ∃ c : Fin (leafN8 (cnotTree sem turn pre rd rdSide ret flipZ flipX s0)) → ℂ,
      (∀ l, leafK8 (cnotTree sem turn pre rd rdSide ret flipZ flipX s0) l * helperIn =
        c l • (helperIn * APFOne.Universal.cnot)) ∧ ∑ l, Complex.normSq (c l) = 1 := by
  choose c hc using every_leaf_of_the_cnot_tree_is_a_multiple_of_cnot_after_the_helpers_start sem turn pre rd rdSide ret flipZ flipX h1 h2 hret hZ hX s0
  refine ⟨c, hc, ?_⟩
  have hsum := leaves_sum_one8 (jsem_complete sem) (cnotTree sem turn pre rd rdSide ret flipZ flipX s0)
  have key : ∑ l, (leafK8 (cnotTree sem turn pre rd rdSide ret flipZ flipX s0) l * helperIn)ᴴ *
      (leafK8 (cnotTree sem turn pre rd rdSide ret flipZ flipX s0) l * helperIn) = 1 := by
    have e : ∀ l, (leafK8 (cnotTree sem turn pre rd rdSide ret flipZ flipX s0) l * helperIn)ᴴ *
        (leafK8 (cnotTree sem turn pre rd rdSide ret flipZ flipX s0) l * helperIn) =
        helperInᴴ * ((leafK8 (cnotTree sem turn pre rd rdSide ret flipZ flipX s0) l)ᴴ *
          leafK8 (cnotTree sem turn pre rd rdSide ret flipZ flipX s0) l) * helperIn := by
      intro l
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [Finset.sum_congr rfl (fun l _ => e l), ← Matrix.sum_mul, ← Matrix.mul_sum, hsum, Matrix.mul_one,
      helperIn_iso]
  have key2 : ∑ l, (leafK8 (cnotTree sem turn pre rd rdSide ret flipZ flipX s0) l * helperIn)ᴴ *
      (leafK8 (cnotTree sem turn pre rd rdSide ret flipZ flipX s0) l * helperIn) =
      ((∑ l, Complex.normSq (c l) : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    have e : ∀ l, (leafK8 (cnotTree sem turn pre rd rdSide ret flipZ flipX s0) l * helperIn)ᴴ *
        (leafK8 (cnotTree sem turn pre rd rdSide ret flipZ flipX s0) l * helperIn) =
        ((Complex.normSq (c l) : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
      intro l
      rw [hc l, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.conjTranspose_mul,
        Matrix.mul_assoc, ← Matrix.mul_assoc helperInᴴ, helperIn_iso, Matrix.one_mul, cnot_unitary,
        Complex.normSq_eq_conj_mul_self, Complex.star_def]
    rw [Finset.sum_congr rfl (fun l _ => e l), ← Finset.sum_smul]
    push_cast
    rfl
  have h00 := congrFun (congrFun (key2.symm.trans key) (0, 0)) (0, 0)
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  exact_mod_cast h00

end CNOT

section Identity

/-- The CNOT identity of `APFSib.Meeting`, its statement unchanged, proved in stages through `core4`, with no
heartbeat option. -/
theorem cnot_from_two_parity_readings_and_a_helper_in_stages (b1 b2 : Bool) (m3 : Fin 2) :
    let Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let ZZ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ := APFTarget.kron (APFTarget.kron Z Z) 1
    let XX : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ := APFTarget.kron (APFTarget.kron 1 X) X
    let P1 : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ := 1 + (if b1 then (1 : ℂ) else -1) • ZZ
    let P2 : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ := 1 + (if b2 then (1 : ℂ) else -1) • XX
    let E : Matrix ((Fin 2 × Fin 2) × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun x y => if x.1.1 = y.1 ∧ x.2 = y.2 then 1 else 0
    let R : Matrix (Fin 2 × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ :=
      Matrix.of fun y x => if x.1.1 = y.1 ∧ x.2 = y.2 ∧ x.1.2 = m3 then 1 else 0
    let C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      APFTarget.kron (if b2 then 1 else Z) (if b1 = decide (m3 = 0) then 1 else X)
    let CN : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.of fun y y' => if y.1 = y'.1 ∧ (y.2 = y'.2 ↔ y'.1 = 0) then 1 else 0
    C * (R * P2 * P1 * E) = (if b2 = false ∧ b1 ≠ decide (m3 = 0) then (-2 : ℂ) else 2) • CN := by
  intro Z X ZZ XX P1 P2 E R C CN
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    exact Real.sqrt_ne_zero'.mpr (by norm_num)
  have hE : E = ((Real.sqrt 2 : ℝ) : ℂ) • helperIn := by
    ext x y
    simp only [E, helperIn, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · exact (mul_inv_cancel₀ hs).symm
    · simp
  have hR : R = readHelper m3 := rfl
  have hCN : CN = APFOne.Universal.cnot := by
    ext ⟨c, t⟩ ⟨c', t'⟩
    fin_cases c <;> fin_cases t <;> fin_cases c' <;> fin_cases t' <;>
      simp [CN, APFTarget.kron, APFOne.Universal.cnot, APFOne.Universal.ctrl, APFOne.Universal.P0,
        APFOne.Universal.P1, APFOne.Universal.Xm]
  have h4 : C * (readHelper m3 * P2 * P1 * helperIn) =
      ((if b2 = false ∧ b1 ≠ decide (m3 = 0) then (-2 : ℂ) else 2) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
        APFOne.Universal.cnot := core4 b1 b2 m3
  rw [hE, hR, hCN, Matrix.mul_smul, Matrix.mul_smul, h4, smul_smul]
  congr 1
  field_simp

end Identity

end APFSib.MeetCNOTThm
