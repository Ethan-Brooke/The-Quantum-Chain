/-
CUT 2026-11-16 by the seat that wrote this file, on the author's "Yes" of 11:20 HST
(RULING_make_the_cut_for_K1_on_the_spine_2026-11-16). Only this block is new. The original header below
it is unchanged. The code is unchanged except as this block says. Where the original header differs from
this block, this block governs. Pre-cut copy: Old/Thm_APFPaper5_K1_ledger_party_score_pre-cut_2026-11-16.lean, sha256
19932323ca9bc3929ce337b30dcb27ca42f759b1c4a87a7627abad8aa1f9950c (the file of bundles v39 to v44).
 - MOVED OUT, unchanged: partyScore_meets_K1_of_own_record, to
   Theorems/Thm_APFPaper5_K1_party_score_of_own_record. It is the one theorem of this file the K1 node
   uses. This file imports that one, so the theorem is still in scope here.
 - Import line added: Thm_APFPaper5_K1_party_score_of_own_record.
 - Left here, unchanged: partyScore_faithful_iff and the six theorems on a record ledger. Seven in all.
 - Still a DRAFT at this hash: not gated, not reviewed, not released, not built in the ledger repo, not
   built on the build machine.
 - Unchanged: no lane; no claim that the transfer is forced, that the carrier gap is closed or narrowed, or
   that Born is derived.
---- original header (2026-11-15) follows ----
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-15; not
 gated, not reviewed, not released, not built in the ledger repo)
name: APFPaper5_K1_ledger_party_score
title: K1's typed conditions for the party score of any keeping rule, from one premise; on a record ledger that premise reads "each distinction, held alone, needs a record of positive cost that the others together do not need"; where the availability sentence holds it follows from the declared B05 for a counted family
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-15 05:07 HST: "1 Confirmed, please proceed" (items 4 and 5 of this seat's list
 of 05:00 HST). Def_APFPaper5_K1_LedgerPartyScore, Def_APFPaper5_K1_PartyScore, Def_APFPaper5_K1_LedgerScore
 (LedgerAvailable, LedgerCounted). Builder seat: record_book_table_satisfies_K1. This seat:
 atomTable_faithful_iff (pass 18), private_positive_record_of_floor (pass 26).
standing: THEOREMS ON DEFINITIONS, on a record ledger (not installed).
 - partyScore_meets_K1_of_own_record and ledger_party_score_meets_K1 carry ONE premise. On a record ledger
   "no record of negative cost" is no premise: a record's cost is typed nonnegative, as the declared
   calibration is.
 - ledger_counted_family_party_score_satisfies_K1 consumes the declared form of B05 as a hypothesis and
   the availability sentence. Availability is the author's call 4 of 2026-11-14 19:57 HST (to be an input
   line, his to install); it is NOT installed. Where it holds a family needs exactly what its members
   need, so there is no joint record.
what this file does NOT say:
 - That the one premise follows from the declared B05 and "counted" where joint records are present. It
   does not: Thm_APFPaper5_K1_free_pair_paid_relation is a record ledger on which B05 holds as declared,
   the pair is counted, and the party score is not faithful.
 - Anything about source data that has no record costs. The pass-29 theorem covers that case in the words
   of the shared cost and cannot be restated with this score.
 - No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
   is derived.
axioms: within propext, Classical.choice, Quot.sound. No sorry.
-/
import Definitions.Def_APFPaper5_K1_LedgerPartyScore
import Definitions.Def_APFPaper5_K1_LedgerScore
import Theorems.Thm_APFPaper5_K1_party_score
import Theorems.Thm_APFPaper5_K1_party_score_of_own_record
import Theorems.Thm_APFPaper5_K1_interface_bridge
import Theorems.Thm_APFPaper1_RecordLedger_laws
import Theorems.Thm_APFB05_capacity_forced_family

set_option autoImplicit false

open APFPaper1 APFPaper1.Source

namespace APFPaper5.K1

/-! ### Any keeping rule -/

section AnyRule
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [Fintype W]

/-- The exact condition, for any keeping rule: the diagonal is nonnegative and faithful exactly when no
nonzero combination of the marks is cancelled by every record of positive cost. -/
theorem partyScore_faithful_iff (w : W → ℝ) (hw : ∀ a, 0 ≤ w a) (keeps : Finset ι → W → Bool) :
    FaithfulNonnegDiagonal (tableForm (partyScore w keeps)) (LinearEquiv.refl ℝ (ι → ℝ)) ↔
      ∀ x : ι → ℝ, (∀ a, 0 < w a → ∑ i, x i * ind (partyMark keeps i a) = 0) → x = 0 := by
  have h : partyScore w keeps = atomTable w (partyMark keeps) := rfl
  rw [h]
  exact atomTable_faithful_iff w hw (partyMark keeps)

end AnyRule

/-! ### On a record ledger -/

section Ledger
variable {D P Record : Type*}

/-- A larger family needs at least what a smaller one needs. -/
theorem familyNeeds_mono (L : RecordLedger D P Record) {S T : Finset D} (h : S ⊆ T) :
    familyNeeds L S ⊆ familyNeeds L T := by
  intro a ha p hp
  exact ha p (fun d hd => hp d (h hd))

/-- What a member needs, its family needs. -/
theorem memberNeeds_subset_familyNeeds (L : RecordLedger D P Record) {S : Finset D} {d : D}
    (hd : d ∈ S) {a : Record} (ha : a ∈ L.needsFin d) : a ∈ familyNeeds L S := by
  intro p hp
  obtain ⟨sigma, hsub, hsuff, _⟩ := hp d hd
  have h1 : a ∈ sigma := L.needsFin_subset_of_sufficient p sigma d hsuff (Finset.mem_coe.mpr ha)
  exact hsub h1

/-- Where some protocol keeps exactly what the members need and serves the family, the family needs
exactly what its members need. -/
theorem familyNeeds_eq_of_exactly_served [DecidableEq Record] (L : RecordLedger D P Record)
    (S : Finset D)
    (hS : ∃ p : P, L.kept p = S.biUnion L.needsFin ∧ ∀ d ∈ S, ∃ sigma : Set Record,
      sigma ⊆ L.maintained p ∧ L.sufficient p sigma d ∧ L.usesToRealize p d sigma) :
    familyNeeds L S = (↑(S.biUnion L.needsFin) : Set Record) := by
  obtain ⟨p, hk, hserve⟩ := hS
  ext a
  constructor
  · intro ha
    have h := ha p hserve
    rw [hk] at h
    exact Finset.mem_coe.mpr h
  · intro ha
    obtain ⟨d, hd, had⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp ha)
    exact memberNeeds_subset_familyNeeds L hd had

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq D]

/-- A record that a distinction needs when held alone and that the others together do not need: that
distinction is party to it and no other is. -/
theorem own_record_of_alone_not_rest (L : RecordLedger D P Record) (dist : ι → D) (i : ι) (a : Record)
    (halone : a ∈ familyNeeds L {dist i})
    (hrest : a ∉ familyNeeds L ((Finset.univ.erase i).image dist)) :
    PartyTo (ledgerKeeps L dist) i a ∧ ∀ j, PartyTo (ledgerKeeps L dist) j a → j = i := by
  constructor
  · refine ⟨∅, ?_, ?_⟩
    · unfold ledgerKeeps
      apply @decide_eq_true _ (Classical.propDecidable _)
      have h : (insert i (∅ : Finset ι)).image dist = {dist i} := by simp
      rw [h]
      exact halone
    · unfold ledgerKeeps
      apply @decide_eq_false _ (Classical.propDecidable _)
      intro h
      exact hrest (familyNeeds_mono L (Finset.image_subset_image (Finset.empty_subset _)) h)
  · rintro j ⟨S, h1, h2⟩
    unfold ledgerKeeps at h1 h2
    have h1' : a ∈ familyNeeds L ((insert j S).image dist) :=
      @of_decide_eq_true _ (Classical.propDecidable _) h1
    have h2' : a ∉ familyNeeds L (S.image dist) :=
      @of_decide_eq_false _ (Classical.propDecidable _) h2
    by_contra hji
    by_cases hiS : i ∈ S
    · exact h2' (familyNeeds_mono L
        (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem dist hiS)) halone)
    · have hsub : insert j S ⊆ Finset.univ.erase i := by
        intro k hk
        rcases Finset.mem_insert.mp hk with h | h
        · exact Finset.mem_erase.mpr ⟨by rw [h]; exact hji, Finset.mem_univ _⟩
        · exact Finset.mem_erase.mpr ⟨fun e => hiS (e ▸ h), Finset.mem_univ _⟩
      exact hrest (familyNeeds_mono L (Finset.image_subset_image hsub) h1')

variable [Fintype Record]

/-- K1's typed conditions for the ledger form of the score, from one premise: each distinction, held
alone, needs a record of positive cost that the others together do not need. -/
theorem ledger_party_score_meets_K1 (L : RecordLedger D P Record) (dist : ι → D)
    (hown : ∀ i, ∃ a, 0 < L.cost a ∧ a ∈ familyNeeds L {dist i} ∧
      a ∉ familyNeeds L ((Finset.univ.erase i).image dist)) :
    IsBilinear (VP := ι → ℝ) (VE := ι → ℝ) (tableForm (ledgerPartyScore L dist)) ∧
      FaithfulNonnegDiagonal (tableForm (ledgerPartyScore L dist)) (LinearEquiv.refl ℝ (ι → ℝ)) := by
  have h : ledgerPartyScore L dist =
      partyScore (fun a => ((L.cost a : NNReal) : ℝ)) (ledgerKeeps L dist) := rfl
  rw [h]
  apply partyScore_meets_K1_of_own_record
  · intro a
    exact NNReal.coe_nonneg _
  · intro i
    obtain ⟨a, hpos, h1, h2⟩ := hown i
    have hp := own_record_of_alone_not_rest L dist i a h1 h2
    exact ⟨a, NNReal.coe_pos.mpr hpos, hp.1, hp.2⟩

/-- Where the availability sentence holds, the one premise follows from the declared B05 for a counted
family, so the ledger form of the score meets K1's typed conditions. -/
theorem ledger_counted_family_party_score_satisfies_K1 [DecidableEq Record]
    (L : RecordLedger D P Record) (tested : D → Prop) (C eps : ℝ)
    (hB05 : APFB05.MarginalFloor (Context := Unit) (D := fun _ => D) (P := fun _ => P)
      (R := fun _ => Finset Record) (Record := fun _ => Record) (fun _ => L.wholeResource)
      (fun _ => L.calibration) (fun _ => L.maintained) (fun _ => L.sufficient)
      (fun _ => L.usesToRealize) (fun _ => tested) (fun _ => C) (fun _ => eps))
    (havail : LedgerAvailable L C) (dist : ι → D) (hcounted : LedgerCounted L tested C dist) :
    IsBilinear (VP := ι → ℝ) (VE := ι → ℝ) (tableForm (ledgerPartyScore L dist)) ∧
      FaithfulNonnegDiagonal (tableForm (ledgerPartyScore L dist)) (LinearEquiv.refl ℝ (ι → ℝ)) := by
  apply ledger_party_score_meets_K1
  intro i
  obtain ⟨hadm, htest, hnov⟩ := hcounted
  have hins : insert (dist i) ((Finset.univ.erase i).image dist) = Finset.univ.image dist := by
    rw [← Finset.image_insert, Finset.insert_erase (Finset.mem_univ i)]
  have hrest : familyAdmissible L.wholeResource L.calibration L.maintained L.sufficient
      L.usesToRealize C ((Finset.univ.erase i).image dist) :=
    APFB05.familyAdmissible_of_subset L.wholeResource L.calibration L.maintained L.sufficient
      L.usesToRealize (Finset.image_subset_image (Finset.erase_subset _ _)) hadm
  have hfull : familyAdmissible L.wholeResource L.calibration L.maintained L.sufficient
      L.usesToRealize C (insert (dist i) ((Finset.univ.erase i).image dist)) := by
    rw [hins]
    exact hadm
  obtain ⟨a, ha, hnot, hpos⟩ := private_positive_record_of_floor L.wholeResource L.calibration
    L.maintained L.sufficient L.usesToRealize L.kept L.needsFin L.cost L.bill_eq_sum
    L.maintained_eq_kept L.needsFin_subset_of_sufficient tested C eps hB05
    ((Finset.univ.erase i).image dist) (dist i) (htest i) hrest hfull (hnov i) (havail _ hrest)
    (havail _ hfull)
  refine ⟨a, hpos, memberNeeds_subset_familyNeeds L (Finset.mem_singleton_self _) ha, ?_⟩
  rw [familyNeeds_eq_of_exactly_served L _ (havail _ hrest)]
  exact fun h => hnot (Finset.mem_coe.mp h)

end Ledger

end APFPaper5.K1
