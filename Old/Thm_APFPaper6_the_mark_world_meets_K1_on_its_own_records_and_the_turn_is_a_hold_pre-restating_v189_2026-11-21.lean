/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_mark_world_meets_K1_on_its_own_records_and_the_turn_is_a_hold
title: The two sides of a mark are a counted family on the place's own source data, so the spine path's K1 holds of them in full; their score is one on the diagonal and nought off it; and the turn is a hold as the spine path's K2 defines one, which rearranges nothing recorded and moves everything held
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The pull-back seat's files, in this tree with their bytes unchanged:
 Def_APFPaper5_K1_SourcePartyScore (SourceCounted, SourceHasOwnPaidRecord, sourceNeeds, sourceKeeps),
 Thm_APFPaper5_K1_identity_exchange (source_counted_family_meets_all_of_K1_with_identity_exchange),
 Def_APFPaper5_K2_Hold (IsHold), Thm_APFPaper5_K2_holds_keep_table (HoldKeepsLedger,
 source_counted_hold_package). This seat's passes 83 to 85, where the forms of K2 and K1 were met by
 what is held and the book of own records was WITHDRAWN (the signs of a way's number are held and not
 recorded: the author's ruling of 2026-11-19 22:39 HST). Here the records are records: a making keeps
 one and bills one unit for it.
status: PROVED of SUPPLIED data, by the spine path's own theorems. K1 is concluded of one context's
 family of two distinctions (the two sides of one mark), in each of the three contexts. It is not
 concluded of the six together: the spine path's K1 is said of one context.
consumes_inputs: none as hypotheses.
statement:
 - (what_a_family_needs_as_the_spine_counts_it, the_records_a_mark_side_needs,
   the_record_of_a_side_is_not_needed_by_the_other) what a family needs, in the spine path's count.
 - (each_side_of_a_mark_has_a_record_of_its_own, each_side_of_a_mark_is_support_novel_over_the_other,
   the_two_sides_of_a_mark_are_in_capacity, the_two_sides_of_a_mark_are_a_counted_family) the two sides
   of a mark are a counted family on the source data.
 - (the_mark_world_meets_all_of_K1_in_each_context) so the spine path's K1 holds of them in full:
   linearized by the mark classes, bilinear, nondegenerate, a faithful diagonal never below nought, no
   orientation form, and the ledger form the table form.
 - (a_set_of_sides_keeps_the_records_of_its_sides, a_side_is_party_to_its_own_record_and_no_other,
   the_score_of_the_two_sides_of_a_mark) the score is one on the diagonal and nought off it.
 - (the_turn_is_a_hold_as_the_spine_defines_one, the_round_is_a_hold_as_the_spine_defines_one,
   the_turn_keeps_K2s_ledger) the turn, and the round of three, is a hold as defined, with the list of
   distinctions left as it is and no side turned over; and K2's ledger is kept.
 - (the_turn_moves_what_is_held) the turn leaves no raw state as it was, where something is held.
not claimed: a score between sides of different marks. The spine path's K1 is said of one context, and
 the number that would stand there (after a gain, the two sides of the next mark weigh the same) is a
 weight of what is held, not a count of records. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APFPaper6_MarkWorldScore
import Theorems.Thm_APFPaper6_the_mark_world_meets_the_eight_declared_forms
import Theorems.Thm_APFPaper5_K1_identity_exchange
import Theorems.Thm_APFPaper5_K2_holds_keep_table
import Definitions.Def_APFPaper5_K2_Hold

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.MarkWorld

/-! ### What a family needs, in the spine path's count -/

/-- The records a family needs, as the spine path counts them (those every protocol serving the family
maintains), are the records of its members. -/
theorem what_a_family_needs_as_the_spine_counts_it (g : Fin 3) (S : Finset (Dist g)) (a : Rc) :
    a ∈ APFPaper5.K1.sourceNeeds (maint g) (suff g) (uses g) S ↔ a ∈ S.biUnion (fam g) := by
  constructor
  · intro h
    obtain ⟨p, hk, hp⟩ := every_family_has_a_protocol_that_keeps_what_it_needs g S
    have h1 : a ∈ maint g p := h p hp
    have h2 : a ∈ keptP g p := Finset.mem_coe.mp h1
    rw [hk] at h2
    exact h2
  · intro h p hp
    obtain ⟨d, hd, hrd⟩ := Finset.mem_biUnion.mp h
    have e : a = recOf g d := Finset.mem_singleton.mp hrd
    obtain ⟨sigma, hs, hsf, _⟩ := hp d hd
    rw [e]
    exact hs hsf

theorem the_records_a_mark_side_needs (g : Fin 3) (s : Bool) :
    ({dd g s} : Finset (Dist g)).biUnion (fam g) = {(g, s)} := by
  rw [Finset.singleton_biUnion]
  show ({recOf g (dd g s)} : Finset Rc) = _
  rw [the_record_a_distinction_needs]

/-- The record of a side is not among the records the other side needs. -/
theorem the_record_of_a_side_is_not_needed_by_the_other (g : Fin 3) (i : Bool) :
    (g, i) ∉ ((Finset.univ.erase i).image (dd g)).biUnion (fam g) := by
  intro h
  obtain ⟨d, hd, hrd⟩ := Finset.mem_biUnion.mp h
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
  have e : (g, i) = recOf g (dd g s) := Finset.mem_singleton.mp hrd
  rw [the_record_a_distinction_needs] at e
  exact (Finset.mem_erase.mp hs).1 (Prod.mk.inj e).2.symm

/-! ### The two sides of a mark are a counted family -/

theorem each_side_of_a_mark_has_a_record_of_its_own (g : Fin 3) :
    APFPaper5.K1.SourceHasOwnPaidRecord (fun _ : Rc => (1 : ℝ)) (maint g) (suff g) (uses g)
      (dd g) := by
  intro i
  refine ⟨(g, i), one_pos, ?_, ?_⟩
  · rw [what_a_family_needs_as_the_spine_counts_it, the_records_a_mark_side_needs]
    exact Finset.mem_singleton_self _
  · rw [what_a_family_needs_as_the_spine_counts_it]
    exact the_record_of_a_side_is_not_needed_by_the_other g i

theorem each_side_of_a_mark_is_support_novel_over_the_other (g : Fin 3) (i : Bool) :
    APFPaper1.Source.supportNovel (wholeRes g) (calibration g) (maint g) (suff g) (uses g)
      ((Finset.univ.erase i).image (dd g)) (dd g i) := by
  refine ⟨1 / 2, by norm_num, fun p hp hbill hsuf => ?_⟩
  obtain ⟨sigma, hs, hsf⟩ := hsuf
  have hsub : ((Finset.univ.erase i).image (dd g)).biUnion (fam g) ⊆ keptP g p := by
    intro a ha
    have h1 : a ∈ maint g p := (what_a_family_needs_as_the_spine_counts_it g _ a).mpr ha p hp
    exact Finset.mem_coe.mp h1
  have hcost : APFPaper1.Source.familyCost (wholeRes g) (calibration g) (maint g) (suff g)
      (uses g) ((Finset.univ.erase i).image (dd g)) =
        ((((Finset.univ.erase i).image (dd g)).biUnion (fam g)).card : ℝ) :=
    family_cost_is_the_number_of_records_needed g ((Finset.univ.erase i).image (dd g))
  rw [the_bill_is_the_number_of_records_kept g p, hcost] at hbill
  have hle : (keptP g p).card ≤ (((Finset.univ.erase i).image (dd g)).biUnion (fam g)).card := by
    have h2 : ((keptP g p).card : ℝ) <
        ((((Finset.univ.erase i).image (dd g)).biUnion (fam g)).card : ℝ) + 1 := by linarith
    have h3 : (keptP g p).card <
        (((Finset.univ.erase i).image (dd g)).biUnion (fam g)).card + 1 := by exact_mod_cast h2
    omega
  have heq : ((Finset.univ.erase i).image (dd g)).biUnion (fam g) = keptP g p :=
    Finset.eq_of_subset_of_card_le hsub hle
  have hin : (g, i) ∈ keptP g p := by
    have h1 : recOf g (dd g i) ∈ maint g p := hs hsf
    rw [the_record_a_distinction_needs] at h1
    exact Finset.mem_coe.mp h1
  rw [← heq] at hin
  exact the_record_of_a_side_is_not_needed_by_the_other g i hin

theorem the_two_sides_of_a_mark_are_in_capacity (g : Fin 3) :
    APFPaper1.Source.familyAdmissible (wholeRes g) (calibration g) (maint g) (suff g) (uses g) 6
      (Finset.univ.image (dd g)) := by
  refine ⟨⟨pBoth g, fun d _ => ⟨maint g (pBoth g), fun _ h => h,
    both_own_records_are_in_the_protocol_that_keeps_both g d, trivial⟩⟩, ?_⟩
  have hc : APFPaper1.Source.familyCost (wholeRes g) (calibration g) (maint g) (suff g)
      (uses g) (Finset.univ.image (dd g)) =
        ((((Finset.univ.image (dd g)).biUnion (fam g)).card : ℕ) : ℝ) :=
    family_cost_is_the_number_of_records_needed g (Finset.univ.image (dd g))
  rw [hc]
  have h6 : ((Finset.univ.image (dd g)).biUnion (fam g)).card ≤ 6 :=
    le_trans (Finset.card_le_univ _) (by simp)
  exact_mod_cast h6

/-- The two sides of a mark are a counted family on the source data of its context: in capacity, each
tested and support-novel over the other, and each with a record of its own that costs something. -/
theorem the_two_sides_of_a_mark_are_a_counted_family (g : Fin 3) :
    APFPaper5.K1.SourceCounted (fun _ : Rc => (1 : ℝ)) (wholeRes g) (calibration g) (maint g)
      (suff g) (uses g) (fun _ : Dist g => True) 6 (dd g) :=
  ⟨⟨the_two_sides_of_a_mark_are_in_capacity g, fun _ => trivial,
    each_side_of_a_mark_is_support_novel_over_the_other g⟩,
    each_side_of_a_mark_has_a_record_of_its_own g⟩

/-- The spine path's K1, in full, of the two sides of a mark, in each context. -/
theorem the_mark_world_meets_all_of_K1_in_each_context (g : Fin 3) :
    APFPaper5.K1.Linearizes (VP := Bool → ℝ) (VE := Bool → ℝ)
        (fun e p : Bool => sideScore g e p) APFPaper5.K1.markClass APFPaper5.K1.markClass
        (APFPaper5.K1.tableForm (sideScore g)) ∧
      APFPaper5.K1.IsBilinear (VP := Bool → ℝ) (VE := Bool → ℝ)
        (APFPaper5.K1.tableForm (sideScore g)) ∧
      APFPaper5.K1.IsNondegenerate (VP := Bool → ℝ) (VE := Bool → ℝ)
        (APFPaper5.K1.tableForm (sideScore g)) ∧
      APFPaper5.K1.FaithfulNonnegDiagonal (APFPaper5.K1.tableForm (sideScore g))
        (LinearEquiv.refl ℝ (Bool → ℝ)) ∧
      (∀ x y : Bool → ℝ,
        APFPaper5.K1.orientationForm (APFPaper5.K1.tableForm (sideScore g))
          (LinearEquiv.refl ℝ (Bool → ℝ)) x y = 0) ∧
      ∀ x y : Bool → ℝ,
        APFPaper5.K1.ledgerForm (APFPaper5.K1.tableForm (sideScore g))
          (LinearEquiv.refl ℝ (Bool → ℝ)) x y = APFPaper5.K1.tableForm (sideScore g) x y :=
  APFPaper5.K1.source_counted_family_meets_all_of_K1_with_identity_exchange (fun _ : Rc => (1 : ℝ))
    (fun _ => zero_le_one) (wholeRes g) (calibration g) (maint g) (suff g) (uses g)
    (fun _ : Dist g => True) 6 (dd g) (the_two_sides_of_a_mark_are_a_counted_family g)

/-! ### The score, written out -/

theorem a_set_of_sides_keeps_the_records_of_its_sides (g : Fin 3) (S : Finset Bool) (a : Rc) :
    APFPaper5.K1.sourceKeeps (maint g) (suff g) (uses g) (dd g) S a = true ↔
      ∃ s ∈ S, a = (g, s) := by
  have h0 : APFPaper5.K1.sourceKeeps (maint g) (suff g) (uses g) (dd g) S a = true ↔
      a ∈ APFPaper5.K1.sourceNeeds (maint g) (suff g) (uses g) (S.image (dd g)) :=
    @decide_eq_true_iff _ (Classical.propDecidable _)
  rw [h0, what_a_family_needs_as_the_spine_counts_it]
  constructor
  · intro h
    obtain ⟨d, hd, hrd⟩ := Finset.mem_biUnion.mp h
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
    have e : a = recOf g (dd g s) := Finset.mem_singleton.mp hrd
    rw [the_record_a_distinction_needs] at e
    exact ⟨s, hs, e⟩
  · rintro ⟨s, hs, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨dd g s, Finset.mem_image.mpr ⟨s, hs, rfl⟩, ?_⟩
    show (g, s) ∈ ({recOf g (dd g s)} : Finset Rc)
    rw [the_record_a_distinction_needs]
    exact Finset.mem_singleton_self _

/-- A side is party to its own record and to no other. -/
theorem a_side_is_party_to_its_own_record_and_no_other (g : Fin 3) (i : Bool) (a : Rc) :
    APFPaper5.K1.PartyTo (APFPaper5.K1.sourceKeeps (maint g) (suff g) (uses g) (dd g)) i a ↔
      a = (g, i) := by
  constructor
  · rintro ⟨S, h1, h2⟩
    obtain ⟨s, hs, e⟩ := (a_set_of_sides_keeps_the_records_of_its_sides g _ a).mp h1
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact e
    · have h3 := (a_set_of_sides_keeps_the_records_of_its_sides g S a).mpr ⟨s, hs', e⟩
      rw [h3] at h2
      exact Bool.noConfusion h2
  · rintro rfl
    refine ⟨∅, (a_set_of_sides_keeps_the_records_of_its_sides g _ _).mpr
      ⟨i, Finset.mem_insert_self i ∅, rfl⟩, ?_⟩
    rw [← Bool.not_eq_true]
    intro h
    obtain ⟨s, hs, _⟩ := (a_set_of_sides_keeps_the_records_of_its_sides g ∅ _).mp h
    exact absurd hs (Finset.notMem_empty s)

/-- K1's score for the two sides of a mark: one on the diagonal and nought off it. -/
theorem the_score_of_the_two_sides_of_a_mark (g : Fin 3) (i j : Bool) :
    sideScore g i j = if i = j then 1 else 0 := by
  have hm : ∀ (k : Bool) (a : Rc),
      APFPaper5.K1.ind (APFPaper5.K1.partyMark
        (APFPaper5.K1.sourceKeeps (maint g) (suff g) (uses g) (dd g)) k a) =
        if a = (g, k) then 1 else 0 := by
    intro k a
    have hp : APFPaper5.K1.partyMark
        (APFPaper5.K1.sourceKeeps (maint g) (suff g) (uses g) (dd g)) k a = true ↔ a = (g, k) :=
      (@decide_eq_true_iff _ (Classical.propDecidable _)).trans
        (a_side_is_party_to_its_own_record_and_no_other g k a)
    by_cases h : a = (g, k)
    · rw [hp.mpr h, if_pos h]
      simp [APFPaper5.K1.ind]
    · have hf : APFPaper5.K1.partyMark
          (APFPaper5.K1.sourceKeeps (maint g) (suff g) (uses g) (dd g)) k a = false := by
        rw [← Bool.not_eq_true]
        exact fun hh => h (hp.mp hh)
      rw [hf, if_neg h]
      simp [APFPaper5.K1.ind]
  show APFPaper5.K1.atomTable (fun _ : Rc => (1 : ℝ)) (APFPaper5.K1.partyMark
    (APFPaper5.K1.sourceKeeps (maint g) (suff g) (uses g) (dd g))) i j = _
  unfold APFPaper5.K1.atomTable
  simp only [hm, one_mul]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, Finset.sum_eq_single (g, i)]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : a = (g, i)
    · have hne : a ≠ (g, j) := by
        rw [ha]
        intro e
        exact hij (Prod.mk.inj e).2
      simp [hne]
    · simp [ha]

/-! ### The turn is a hold as the spine path defines one -/

/-- The turn to the next axis is a hold as the spine path's K2 defines one: it leaves the list of
distinctions as it is, turns no side over, and keeps the table. On what is recorded it does nothing. -/
theorem the_turn_is_a_hold_as_the_spine_defines_one (g : Fin 3) :
    APFPaper5.K2.IsHold (readDist g) (dd g) (sideScore g) turnOnce 1 (fun _ => false) := by
  refine ⟨fun i x => ?_, fun _ _ => rfl⟩
  cases i <;> (simp only [Equiv.Perm.coe_one, id_eq, Bool.false_xor]; rfl)

/-- So is the round of the three axes. -/
theorem the_round_is_a_hold_as_the_spine_defines_one (g : Fin 3) :
    APFPaper5.K2.IsHold (readDist g) (dd g) (sideScore g) turnRound 1 (fun _ => false) := by
  refine ⟨fun i x => ?_, fun _ _ => rfl⟩
  cases i <;> (simp only [Equiv.Perm.coe_one, id_eq, Bool.false_xor]; rfl)

/-- K2's ledger is kept, by the spine path's own package. -/
theorem the_turn_keeps_K2s_ledger (g : Fin 3) : APFPaper5.K2.HoldKeepsLedger (sideScore g) 1 :=
  APFPaper5.K2.source_counted_hold_package (fun _ : Rc => (1 : ℝ)) (fun _ => zero_le_one)
    (wholeRes g) (calibration g) (maint g) (suff g) (uses g) (fun _ : Dist g => True) 6 (dd g)
    (the_two_sides_of_a_mark_are_a_counted_family g) 1 (fun _ _ => rfl)

/-- The turn leaves no raw state as it was, where something is held. -/
theorem the_turn_moves_what_is_held (x : St) (h : x.2 ≠ ⟨0, 0, 0, 0⟩) : turnOnce x ≠ x := by
  intro e
  apply h
  have e2 : relay x.2 = x.2 := congrArg Prod.snd e
  have h1 : x.2.r - x.2.z = x.2.r := congrArg Num4.r e2
  have h2 : x.2.x + x.2.y = x.2.x := congrArg Num4.x e2
  have h3 : x.2.r + x.2.z = x.2.y := congrArg Num4.y e2
  have h4 : x.2.x - x.2.y = x.2.z := congrArg Num4.z e2
  ext <;> (show _ = (0 : ℤ)) <;> omega

end APFPaper6.MarkWorld
