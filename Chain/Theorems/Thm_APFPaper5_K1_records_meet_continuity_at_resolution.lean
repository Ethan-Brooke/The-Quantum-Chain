/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_K1_records_meet_continuity_at_resolution
title: The records of a region of n distinctions meet the re-read continuity clause at fineness 1/n, and so to any fineness as regions grow
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper5_K3_ContinuityAtResolution (the author's ruling of 2026-11-14 12:47 HST,
 RULING_continuity_reread_2026-11-14); Def_APFPaper5_K1_PairTurns. Paper 5 Supplement v7.33:3559-3564
 (finite-resolution orbit cover). FOUNDATION_INPUTS B04 and B05 are named in one statement's reading and are
 not consumed.
consumes_inputs: none.
named_hypotheses: none. The set of turns is supplied (pairTurns): that its members are admitted holds, and
 that a hold may act on one record of a pair and leave the other, are not shown.
statement: (count_value_near) for n at least 1, every real t between -1 and 1 is no further than 1/n from
 (n - 2k)/n for some k up to n. (exists_record_at) from any record, some record is opposed to it on exactly
 k distinctions. (records_range_at_resolution, records_turns_reach_at_resolution, pairTurns_lose_nothing,
 records_meet_continuity_at_resolution) the three parts of the clause, and the clause, at fineness 1/n, for
 the relation of two records and the supplied turns. (records_meet_continuity_to_any_fineness) the clause as
 re-read holds for the family of regions numbered by size. (records_move_at_resolution) with at least two
 distinctions, from every pair of records some turn changes the relation.
 (resolution_floor_of_capacity) arithmetic: if n distinctions are each charged at least eps and the charge
 in all is at most C, the fineness 2/n is no finer than 2 eps / C.
reading: on records the re-read clause is a theorem. What it leaves to be supplied is physical: that the
 turns are admitted, and that regions are large. The last statement says how large: where every distinction
 of a region is charged a floor (B05's case) out of a finite capacity (B04), the fineness at that interface
 stops; "to any fineness" is then said of larger and larger regions, not of one interface.
not_claimed: that B05's floor applies to every distinction of a region; that the turns are admitted.
-/
import Definitions.Def_APFPaper5_K1_PairTurns
import Theorems.Thm_APFPaper5_K3_continuity_at_resolution
import Theorems.Thm_APFPaper5_K1_hold_turns_one_over
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option autoImplicit false
namespace APFPaper5.K1

open APFPaper5.K3

theorem count_value_near (N : ℕ) (hN : 0 < N) (t : ℝ) (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    ∃ k : ℕ, k ≤ N ∧ |((N : ℝ) - 2 * (k : ℝ)) / (N : ℝ) - t| ≤ 1 / (N : ℝ) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (1 - t) * (N : ℝ) / 2 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    have : 0 ≤ (1 - t) * (N : ℝ) := mul_nonneg (by linarith) hNr.le
    linarith
  have hxN : x ≤ (N : ℝ) := by
    rw [hx]
    have : (1 - t) * (N : ℝ) ≤ 2 * (N : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hNr.le
    linarith
  have hk1 : ((⌊x + 1 / 2⌋₊ : ℕ) : ℝ) ≤ x + 1 / 2 := Nat.floor_le (by linarith)
  have hk2 : x + 1 / 2 < ((⌊x + 1 / 2⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkN : ⌊x + 1 / 2⌋₊ ≤ N := by
    have h : ((⌊x + 1 / 2⌋₊ : ℕ) : ℝ) < ((N + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have := Nat.cast_lt.mp h
    omega
  refine ⟨⌊x + 1 / 2⌋₊, hkN, ?_⟩
  have e : ((N : ℝ) - 2 * ((⌊x + 1 / 2⌋₊ : ℕ) : ℝ)) / (N : ℝ) - t
      = (2 * x - 2 * ((⌊x + 1 / 2⌋₊ : ℕ) : ℝ)) * (1 / (N : ℝ)) := by
    rw [hx]
    field_simp
    ring
  have hpos : 0 < 1 / (N : ℝ) := by positivity
  rw [e, abs_le]
  constructor
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * x - 2 * ((⌊x + 1 / 2⌋₊ : ℕ) : ℝ) + 1)
      hpos.le]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (2 * x - 2 * ((⌊x + 1 / 2⌋₊ : ℕ) : ℝ)))
      hpos.le]

theorem exists_record_at {D : Type*} [Fintype D] [DecidableEq D] (v : D → Bool) (k : ℕ)
    (hk : k ≤ Fintype.card D) :
    ∃ w : D → Bool, overlapOn Finset.univ v w = (Fintype.card D : ℝ) - 2 * (k : ℝ) := by
  obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq (n := k) (s := (Finset.univ : Finset D))
    (hk.trans_eq Finset.card_univ.symm)
  obtain ⟨w, _, hw⟩ := every_number_of_oppositions_occurs Finset.univ T hT v
  exact ⟨w, by rw [hw, Finset.card_univ, hc]⟩

theorem records_range_at_resolution (D : Type*) [Fintype D] [DecidableEq D] [Nonempty D] :
    RangesAtResolution (relOfPair (D := D)) (-1) 1 (1 / (Fintype.card D : ℝ)) := by
  refine ⟨by norm_num, fun t h1 h2 => ?_⟩
  obtain ⟨k, hk, hb⟩ := count_value_near (Fintype.card D) Fintype.card_pos t h1 h2
  obtain ⟨w, hw⟩ := exists_record_at (fun _ : D => false) k hk
  refine ⟨(fun _ => false, w), ?_⟩
  show |overlapOn Finset.univ (fun _ : D => false) w / (Fintype.card D : ℝ) - t| ≤ _
  rw [hw]
  exact hb

theorem records_turns_reach_at_resolution (D : Type*) [Fintype D] [DecidableEq D] [Nonempty D] :
    TurnsReachAtResolution (relOfPair (D := D)) (-1) 1 (1 / (Fintype.card D : ℝ))
      (pairTurns D) := by
  rintro ⟨v, w⟩ t h1 h2
  obtain ⟨k, hk, hb⟩ := count_value_near (Fintype.card D) Fintype.card_pos t h1 h2
  obtain ⟨w', hw'⟩ := exists_record_at v k hk
  have e : holdStep (fun d => xor (w d) (w' d)) (Equiv.refl D) w = w' := by
    funext d
    show xor (xor (w d) (w' d)) (w d) = w' d
    cases w d <;> cases w' d <;> rfl
  refine ⟨fun p => (p.1, holdStep (fun d => xor (w d) (w' d)) (Equiv.refl D) p.2),
    ⟨_, _, rfl⟩, ?_⟩
  show |overlapOn Finset.univ v (holdStep (fun d => xor (w d) (w' d)) (Equiv.refl D) w)
      / (Fintype.card D : ℝ) - t| ≤ _
  rw [e, hw']
  exact hb

theorem pairTurns_lose_nothing (D : Type*) : TurnsLoseNothing (pairTurns D) := by
  rintro F ⟨f, sigma, rfl⟩
  refine ⟨fun p => (p.1, holdStep (fun d => f (sigma.symm d)) sigma.symm p.2), ⟨_, _, rfl⟩, ?_⟩
  intro p
  have e : holdStep (fun d => f (sigma.symm d)) sigma.symm (holdStep f sigma p.2) = p.2 := by
    funext d
    show xor (f (sigma.symm d)) (xor (f (sigma.symm d)) (p.2 (sigma (sigma.symm d)))) = p.2 d
    rw [Equiv.apply_symm_apply, bool_cancel]
  show (p.1, holdStep (fun d => f (sigma.symm d)) sigma.symm (holdStep f sigma p.2)) = p
  rw [e]

theorem records_meet_continuity_at_resolution (D : Type*) [Fintype D] [DecidableEq D]
    [Nonempty D] :
    ContinuityAtResolution (relOfPair (D := D)) (-1) 1 (1 / (Fintype.card D : ℝ))
      (pairTurns D) :=
  ⟨records_range_at_resolution D, records_turns_reach_at_resolution D, pairTurns_lose_nothing D⟩

theorem records_meet_continuity_to_any_fineness :
    ContinuityToAnyFineness (fun n => (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool))
      (fun _ => relOfPair) (-1) 1 (fun n => pairTurns (Fin (n + 1))) := by
  intro delta hd
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / delta)
  refine ⟨N, fun n hn => ?_⟩
  refine continuityAtResolution_mono _ _ _ _ _ _ ?_
    (records_meet_continuity_at_resolution (Fin (n + 1)))
  rw [Fintype.card_fin]
  have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h5 := mul_lt_mul_of_pos_left hN hd
  rw [mul_one_div_cancel hd.ne'] at h5
  have h6 : 1 / ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) = 1 := one_div_mul_cancel hpos.ne'
  have h7 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  nlinarith

theorem records_move_at_resolution (D : Type*) [Fintype D] [DecidableEq D]
    (hD : 2 ≤ Fintype.card D) (p : (D → Bool) × (D → Bool)) :
    ∃ F ∈ pairTurns D, relOfPair (F p) ≠ relOfPair p := by
  have hne : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  have hc : (2 : ℝ) ≤ (Fintype.card D : ℝ) := by exact_mod_cast hD
  have hpos : (0 : ℝ) < (Fintype.card D : ℝ) := by linarith
  have h6 : 1 / (Fintype.card D : ℝ) * (Fintype.card D : ℝ) = 1 := one_div_mul_cancel hpos.ne'
  refine moves_at_resolution relOfPair (-1) 1 _ (pairTurns D) ?_
    (records_meet_continuity_at_resolution D) p
  nlinarith

theorem resolution_floor_of_capacity (n : ℕ) (hn : 0 < n) (C eps : ℝ) (heps : 0 < eps)
    (hbill : (n : ℝ) * eps ≤ C) : 2 * eps / C ≤ 2 / (n : ℝ) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hC : 0 < C := lt_of_lt_of_le (mul_pos hn' heps) hbill
  have e : 2 / (n : ℝ) - 2 * eps / C = 2 * (C - (n : ℝ) * eps) / ((n : ℝ) * C) := by
    field_simp
  have h0 : 0 ≤ 2 * (C - (n : ℝ) * eps) / ((n : ℝ) * C) :=
    div_nonneg (by linarith) (mul_pos hn' hC).le
  linarith

end APFPaper5.K1
