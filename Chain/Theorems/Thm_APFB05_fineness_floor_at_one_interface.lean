/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFB05_fineness_floor_at_one_interface
title: At one context, a family built by adding support-novel distinctions is resolved no finer than the floor over the capacity; B02's second sentence resolves it exactly that far
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: FOUNDATION_INPUTS.json revision 2026-11-14.1: declared input B05 in declared form
 (APFB05.MarginalFloor); B04 through the capacity in ledger admissibility; declared input B02, second
 sentence. The author's rulings of 2026-11-14 12:47 HST (RULING_continuity_reread_2026-11-14) and 13:00 HST
 (RULING_fineness_across_regions_2026-11-14). Paper 1 Supplement v9.28:2615-2617 (support novelty).
consumes_inputs: B05 (APFB05.MarginalFloor) and, through ledger admissibility, the capacity of B04, in the
 statements under APFB05. B02's second sentence (EveryCombinationHeld) in the statement under APFB02 and in
 fineness_at_one_interface.
named_hypotheses: none. The chain condition (each distinction added is tested and support-novel over those
 before it, every stage admissible) is the hypothesis of the ledger's own chain bound; it is not shown of any
 region here.
statement: (APFB05.chain_card_le) a family built from nothing by n additions has at most n members.
 (APFB05.family_charge_le_capacity) under B05, for such a chain, the number of members times the floor is at
 most the capacity. (APFB05.family_fineness_floor) so floor over capacity is at most one over the number of
 members. (APFB05.capacity_over_floor_at_least) if the family is resolved to a fineness delta, capacity over
 floor is at least 1/delta. (APFB02.relation_ranges_on_family_at_resolution) under B02's second sentence the
 relation between two states, read on a nonempty finite family, ranges over [-1, 1] at fineness one over the
 number of members. (APFB05.fineness_at_one_interface) both together.
reading: at one context the relation is resolved to one part in n by B02, and n is at most capacity over
 floor by B04 and B05, for families of support-novel distinctions. "To any fineness" is therefore said of
 contexts whose capacity over floor grows without bound, as the author ruled at 13:00 HST.
not_claimed: that every distinction of a region is support-novel over the others (B02's second sentence is
 about states; support novelty is about records; Thm_APFB05_Worlds_one_protocol_keeps_all shows the cost
 inputs and the second sentence do not give it); that contexts of large capacity over floor exist.
-/
import Theorems.Thm_APFB05_novel_chain_stagewise
import Theorems.Thm_APFB02_relation_ranges_at_resolution
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

open APFPaper1.Source APFPaper5.K1 APFPaper5.K3

theorem APFB05.chain_card_le {D : Type*} [DecidableEq D] (n : ℕ) (S : ℕ → Finset D)
    (d : ℕ → D) (h0 : S 0 = ∅) (hstep : ∀ i < n, S (i + 1) = insert (d i) (S i)) :
    (S n).card ≤ n := by
  have key : ∀ k : ℕ, k ≤ n → (S k).card ≤ k := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [h0, Finset.card_empty]
    | succ k ih =>
      intro hk
      have hk' : k < n := hk
      rw [hstep k hk']
      exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (ih (Nat.le_of_lt hk')))
  exact key n le_rfl

theorem APFB05.family_charge_le_capacity
    {Context : Type*} {D P R Record : Context → Type*} [∀ g, DecidableEq (D g)]
    (wholeResource : (g : Context) → P g → R g)
    (calibration : (g : Context) → R g → NNReal)
    (maintained : (g : Context) → P g → Set (Record g))
    (sufficient : (g : Context) → P g → Set (Record g) → D g → Prop)
    (usesToRealize : (g : Context) → P g → D g → Set (Record g) → Prop)
    (tested : (g : Context) → D g → Prop) (C epsilon : Context → ℝ)
    (hB05 : APFB05.MarginalFloor wholeResource calibration maintained sufficient usesToRealize
      tested C epsilon)
    (g : Context) (n : ℕ) (S : ℕ → Finset (D g)) (d : ℕ → D g) (h0 : S 0 = ∅)
    (hstep : ∀ i < n, S (i + 1) = insert (d i) (S i))
    (htested : ∀ i < n, tested g (d i))
    (hnovel : ∀ i < n, supportNovel (wholeResource g) (calibration g) (maintained g)
      (sufficient g) (usesToRealize g) (S i) (d i))
    (hadm : ∀ i ≤ n, familyAdmissible (wholeResource g) (calibration g) (maintained g)
      (sufficient g) (usesToRealize g) (C g) (S i)) :
    ((S n).card : ℝ) * epsilon g ≤ C g := by
  obtain ⟨h1, _⟩ := APFB05.novel_chain_bound_stagewise wholeResource calibration maintained
    sufficient usesToRealize tested C epsilon hB05 g n S d hstep htested hnovel hadm
  have heps : 0 < epsilon g := (hB05 g).1
  have hcost := (hadm n le_rfl).2
  have hcard : ((S n).card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (APFB05.chain_card_le n S d h0 hstep)
  have h2 : ((S n).card : ℝ) * epsilon g ≤ (n : ℝ) * epsilon g :=
    mul_le_mul_of_nonneg_right hcard heps.le
  linarith

theorem APFB05.family_fineness_floor
    {Context : Type*} {D P R Record : Context → Type*} [∀ g, DecidableEq (D g)]
    (wholeResource : (g : Context) → P g → R g)
    (calibration : (g : Context) → R g → NNReal)
    (maintained : (g : Context) → P g → Set (Record g))
    (sufficient : (g : Context) → P g → Set (Record g) → D g → Prop)
    (usesToRealize : (g : Context) → P g → D g → Set (Record g) → Prop)
    (tested : (g : Context) → D g → Prop) (C epsilon : Context → ℝ)
    (hB05 : APFB05.MarginalFloor wholeResource calibration maintained sufficient usesToRealize
      tested C epsilon)
    (g : Context) (n : ℕ) (S : ℕ → Finset (D g)) (d : ℕ → D g) (h0 : S 0 = ∅)
    (hstep : ∀ i < n, S (i + 1) = insert (d i) (S i))
    (htested : ∀ i < n, tested g (d i))
    (hnovel : ∀ i < n, supportNovel (wholeResource g) (calibration g) (maintained g)
      (sufficient g) (usesToRealize g) (S i) (d i))
    (hadm : ∀ i ≤ n, familyAdmissible (wholeResource g) (calibration g) (maintained g)
      (sufficient g) (usesToRealize g) (C g) (S i))
    (hne : (S n).Nonempty) :
    epsilon g / C g ≤ 1 / ((S n).card : ℝ) := by
  have hC := APFB05.family_charge_le_capacity wholeResource calibration maintained sufficient
    usesToRealize tested C epsilon hB05 g n S d h0 hstep htested hnovel hadm
  have heps : 0 < epsilon g := (hB05 g).1
  have hpos : (0 : ℝ) < ((S n).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hCpos : 0 < C g := lt_of_lt_of_le (mul_pos hpos heps) hC
  have e : 1 / ((S n).card : ℝ) - epsilon g / C g
      = (C g - ((S n).card : ℝ) * epsilon g) / (((S n).card : ℝ) * C g) := by
    field_simp
  have h0' : 0 ≤ (C g - ((S n).card : ℝ) * epsilon g) / (((S n).card : ℝ) * C g) :=
    div_nonneg (by linarith) (mul_pos hpos hCpos).le
  linarith

theorem APFB05.capacity_over_floor_at_least
    {Context : Type*} {D P R Record : Context → Type*} [∀ g, DecidableEq (D g)]
    (wholeResource : (g : Context) → P g → R g)
    (calibration : (g : Context) → R g → NNReal)
    (maintained : (g : Context) → P g → Set (Record g))
    (sufficient : (g : Context) → P g → Set (Record g) → D g → Prop)
    (usesToRealize : (g : Context) → P g → D g → Set (Record g) → Prop)
    (tested : (g : Context) → D g → Prop) (C epsilon : Context → ℝ)
    (hB05 : APFB05.MarginalFloor wholeResource calibration maintained sufficient usesToRealize
      tested C epsilon)
    (g : Context) (n : ℕ) (S : ℕ → Finset (D g)) (d : ℕ → D g) (h0 : S 0 = ∅)
    (hstep : ∀ i < n, S (i + 1) = insert (d i) (S i))
    (htested : ∀ i < n, tested g (d i))
    (hnovel : ∀ i < n, supportNovel (wholeResource g) (calibration g) (maintained g)
      (sufficient g) (usesToRealize g) (S i) (d i))
    (hadm : ∀ i ≤ n, familyAdmissible (wholeResource g) (calibration g) (maintained g)
      (sufficient g) (usesToRealize g) (C g) (S i))
    (hne : (S n).Nonempty) (delta : ℝ) (hd : 0 < delta)
    (hfine : 1 / ((S n).card : ℝ) ≤ delta) :
    1 / delta ≤ C g / epsilon g := by
  have hC := APFB05.family_charge_le_capacity wholeResource calibration maintained sufficient
    usesToRealize tested C epsilon hB05 g n S d h0 hstep htested hnovel hadm
  have heps : 0 < epsilon g := (hB05 g).1
  have hpos : (0 : ℝ) < ((S n).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have h6 : 1 / ((S n).card : ℝ) * ((S n).card : ℝ) = 1 := one_div_mul_cancel hpos.ne'
  have h7 : 1 ≤ delta * ((S n).card : ℝ) := by
    have := mul_le_mul_of_nonneg_right hfine hpos.le
    linarith
  have h8 : epsilon g ≤ delta * C g := by
    have h9 : epsilon g ≤ delta * ((S n).card : ℝ) * epsilon g := by
      have := mul_le_mul_of_nonneg_right h7 heps.le
      linarith
    have h10 : delta * (((S n).card : ℝ) * epsilon g) ≤ delta * C g :=
      mul_le_mul_of_nonneg_left hC hd.le
    linarith
  have e : C g / epsilon g - 1 / delta = (delta * C g - epsilon g) / (epsilon g * delta) := by
    field_simp
  have h0' : 0 ≤ (delta * C g - epsilon g) / (epsilon g * delta) :=
    div_nonneg (by linarith) (mul_pos heps hd).le
  linarith

theorem APFB02.relation_ranges_on_family_at_resolution {X D : Type*} [DecidableEq D]
    (reads : D → X → Bool) (hcube : APFB02.EveryCombinationHeld reads) (S : Finset D)
    (hS : S.Nonempty) :
    RangesAtResolution
      (fun p : X × X =>
        overlapOn S (fun d => reads d p.1) (fun d => reads d p.2) / (S.card : ℝ))
      (-1) 1 (1 / (S.card : ℝ)) := by
  refine ⟨by norm_num, fun t h1 h2 => ?_⟩
  obtain ⟨k, hk, hb⟩ := count_value_near S.card (Finset.card_pos.mpr hS) t h1 h2
  obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq (n := k) (s := S) hk
  obtain ⟨x, y, _, hxy⟩ := relation_takes_every_value reads hcube S T hT
  refine ⟨(x, y), ?_⟩
  show |overlapOn S (fun d => reads d x) (fun d => reads d y) / (S.card : ℝ) - t| ≤ _
  rw [hxy, hc]
  exact hb

theorem APFB05.fineness_at_one_interface
    {Context : Type*} {D P R Record : Context → Type*} [∀ g, DecidableEq (D g)]
    (wholeResource : (g : Context) → P g → R g)
    (calibration : (g : Context) → R g → NNReal)
    (maintained : (g : Context) → P g → Set (Record g))
    (sufficient : (g : Context) → P g → Set (Record g) → D g → Prop)
    (usesToRealize : (g : Context) → P g → D g → Set (Record g) → Prop)
    (tested : (g : Context) → D g → Prop) (C epsilon : Context → ℝ)
    (hB05 : APFB05.MarginalFloor wholeResource calibration maintained sufficient usesToRealize
      tested C epsilon)
    (g : Context) {X : Type*} (reads : D g → X → Bool)
    (hcube : APFB02.EveryCombinationHeld reads)
    (n : ℕ) (S : ℕ → Finset (D g)) (d : ℕ → D g) (h0 : S 0 = ∅)
    (hstep : ∀ i < n, S (i + 1) = insert (d i) (S i))
    (htested : ∀ i < n, tested g (d i))
    (hnovel : ∀ i < n, supportNovel (wholeResource g) (calibration g) (maintained g)
      (sufficient g) (usesToRealize g) (S i) (d i))
    (hadm : ∀ i ≤ n, familyAdmissible (wholeResource g) (calibration g) (maintained g)
      (sufficient g) (usesToRealize g) (C g) (S i))
    (hne : (S n).Nonempty) :
    RangesAtResolution
        (fun p : X × X =>
          overlapOn (S n) (fun e => reads e p.1) (fun e => reads e p.2) / ((S n).card : ℝ))
        (-1) 1 (1 / ((S n).card : ℝ)) ∧
      epsilon g / C g ≤ 1 / ((S n).card : ℝ) :=
  ⟨APFB02.relation_ranges_on_family_at_resolution reads hcube (S n) hne,
    APFB05.family_fineness_floor wholeResource calibration maintained sufficient usesToRealize
      tested C epsilon hB05 g n S d h0 hstep htested hnovel hadm hne⟩
