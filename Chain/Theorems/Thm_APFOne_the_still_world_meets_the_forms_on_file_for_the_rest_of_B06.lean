/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFOne_the_still_world_meets_the_forms_on_file_for_the_rest_of_B06
title: The still world meets the forms on file for the rest of B06, as the mark world does
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 14:55 Pacific: "File this as the close-out plan and start"; the plan
 (Amendment F, item 1), the from-the-inputs check as put to him at 11:57 and in this seat's advice on the point of
 order: re-run the world where nothing moves against inputs revision 2026-11-20.2. FOUNDATION_INPUTS at
 2026-11-20.2 (sha256 05c831bf...), its six commitments. The mark world of Paper 6 and its files of passes 95 to 99,
 from which this file is made.
status: Every statement is about the SUPPLIED still world (and, in the last file, the SUPPLIED mark world). Nothing is
 derived from the inputs. The form of the reduced B06 is the proposed form on file, PROPOSED_NOT_CERTIFIED. Theorem
 names are kept as in the mark world's files; here they are said of the still world, in namespace APFOne.StillWorld.
statement: in words.
 1. The theorems of Thm_APFPaper6_the_mark_world_meets_the_forms_on_file_for_the_rest_of_B06, said of the still world.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheStillWorldGains
import Theorems.Thm_APFOne_the_still_world_meets_the_eight_declared_forms
import Theorems.Thm_APFB07b_unique_minimum_where_no_tie
import Theorems.Thm_APFPaper1_the_occupant_statement_from_the_one_item
import Theorems.Thm_APFPaper1_what_drawing_is_keeping_gives
import Theorems.Thm_APFPaper5_K1_counted_from_the_occupant_statement
import Theorems.Thm_APFPaper1_keeping_nothing_costs_nothing

set_option autoImplicit false
open Function
open APFPaper1.Continuation APFPaper1.NarrowOnWords APFPaper1.Source APFPaper5.K1 APFPaper5.K2
open APFPaper6.TurnRule3

namespace APFOne.StillWorld

/-! ### The one item, in each context -/

/-- A member's record is needed by its family. -/
theorem a_members_record_is_needed_by_its_family (g : Fin 3) (S : Finset (Dist g)) (d : Dist g)
    (hd : d ∈ S) : recOf g d ∈ sourceNeeds (maint g) (suff g) (uses g) S := by
  intro q hq
  obtain ⟨sigma, hs, hsf, _⟩ := hq d hd
  exact hs hsf

theorem keeping_what_a_family_needs_draws_it (g : Fin 3) :
    KeepingDraws (maint g) (suff g) (uses g) := by
  intro p S hsub d hd
  exact ⟨maint g p, fun _ h => h, hsub (a_members_record_is_needed_by_its_family g S d hd), trivial⟩

/-- Every record a protocol keeps is the record of a distinction of its context that the protocol
draws. This is where the choice of protocols is used: a protocol keeps records of its own mark only. -/
theorem every_record_kept_is_drawn (g : Fin 3) :
    EveryRecordIsDrawn (maint g) (suff g) (uses g) (fun _ : Dist g => True) := by
  intro p r hr
  have hg : r.1 = g := p.property r (Finset.mem_coe.mp hr)
  obtain ⟨c, s⟩ := r
  have hc : c = g := hg
  rw [hc] at hr ⊢
  have hrec : recOf g (dd g s) = (g, s) := the_record_a_distinction_needs g s
  refine ⟨{dd g s}, Finset.singleton_nonempty _, fun _ _ => trivial, fun d hd => ?_, ?_⟩
  · rw [Finset.mem_singleton.mp hd]
    refine ⟨maint g p, fun _ h => h, ?_, trivial⟩
    show recOf g (dd g s) ∈ maint g p
    rw [hrec]
    exact hr
  · have h := a_members_record_is_needed_by_its_family g {dd g s} (dd g s)
      (Finset.mem_singleton_self _)
    rw [hrec] at h
    exact h

theorem the_bill_is_one_unit_a_record (g : Fin 3) :
    BillIsEpsilonPerRecord (wholeRes g) (calibration g) (maint g) (keptP g) 1 := by
  refine ⟨fun _ => rfl, fun p => ?_⟩
  show ((((keptP g p).card : ℕ) : NNReal) : ℝ) = 1 * (((keptP g p).card : ℕ) : ℝ)
  simp

/-- The one item holds in each context of this world. -/
theorem drawing_is_keeping_in_each_context (g : Fin 3) :
    DrawingIsKeeping (wholeRes g) (calibration g) (maint g) (suff g) (uses g)
      (fun _ : Dist g => True) (keptP g) 1 :=
  ⟨keeping_what_a_family_needs_draws_it g, every_record_kept_is_drawn g, one_pos,
    the_bill_is_one_unit_a_record g⟩

/-- A word of reading fragments, taken as a protocol, draws a distinction exactly when the
distinction's side is among its fragments. -/
theorem a_reading_protocol_draws_iff (g : Fin 3) (l : List Bool) (d : Dist g) :
    (∃ sigma : Set Rc,
        sigma ⊆ maint g (pOf g l) ∧ suff g (pOf g l) sigma d ∧ uses g (pOf g l) d sigma) ↔
      d.val probe ∈ l := by
  constructor
  · rintro ⟨sigma, hs, hd, _⟩
    have h1 : recOf g d ∈ maint g (pOf g l) := hs hd
    have h2 : recOf g d ∈ keptP g (pOf g l) := Finset.mem_coe.mp h1
    rw [what_a_reading_protocol_keeps] at h2
    obtain ⟨s, hs', he⟩ := Finset.mem_image.mp h2
    have e : s = d.val probe := (Prod.mk.inj he).2
    rw [← e]
    exact List.mem_toFinset.mp hs'
  · intro h
    refine ⟨maint g (pOf g l), fun _ hr => hr, ?_, trivial⟩
    show recOf g d ∈ (↑(keptP g (pOf g l)) : Set Rc)
    rw [what_a_reading_protocol_keeps]
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d.val probe, List.mem_toFinset.mpr h, rfl⟩)

/-- In every context some protocol draws no distinction: the word that does nothing. -/
theorem the_empty_protocol_draws_nothing (g : Fin 3) :
    DrawsExactly (maint g) (suff g) (uses g) (fun _ : Dist g => True) (pOf g []) ∅ := by
  refine ⟨fun d hd => absurd hd (Finset.notMem_empty d), fun d _ hdraw => ?_⟩
  exact absurd ((a_reading_protocol_draws_iff g [] d).mp hdraw) (List.not_mem_nil)

/-- The occupant's protocol draws exactly the occupant's family. -/
theorem the_occupants_protocol_draws_exactly_its_family :
    DrawsExactly (maint 0) (suff 0) (uses 0) (fun _ : Dist 0 => True) pKeep heldD := by
  refine ⟨fun d hd => (a_reading_protocol_draws_iff 0 [true] d).mpr ?_, fun d _ hdraw => ?_⟩
  · rw [Finset.mem_singleton.mp hd]
    exact List.mem_singleton.mpr rfl
  · have h1 := (a_reading_protocol_draws_iff 0 [true] d).mp hdraw
    have h2 : d.val probe = true := List.mem_singleton.mp h1
    rcases a_context_has_its_two_distinctions_and_no_other 0 d with rfl | rfl
    · exact Finset.mem_singleton_self _
    · exact Bool.noConfusion (show false = true from h2)

/-- Every part of the occupant's family, the empty part included, is drawn alone by a protocol. -/
theorem every_part_of_the_occupants_family_is_drawn_alone :
    EveryPartDrawnAlone (maint 0) (suff 0) (uses 0) (fun _ : Dist 0 => True) heldD := by
  intro S hS
  by_cases h : dd 0 true ∈ S
  · have hSe : S = heldD := by
      apply Finset.Subset.antisymm hS
      intro d hd
      rw [Finset.mem_singleton.mp hd]
      exact h
    rw [hSe]
    exact ⟨pKeep, the_occupants_protocol_draws_exactly_its_family⟩
  · have hSe : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro d hd
      have hd' : d = dd 0 true := Finset.mem_singleton.mp (hS hd)
      rw [hd'] at hd
      exact h hd
    rw [hSe]
    exact ⟨pOf 0 [], the_empty_protocol_draws_nothing 0⟩

/-! ### The candidate forms on file for sentences 5 to 13 of B06 as installed -/

/-- Sentences 7 to 10 (the occupant statement, as typed on file), of the occupant's protocol. -/
theorem the_occupant_statement_holds :
    OccupantStatementInFull (wholeRes 0) (calibration 0) (maint 0) (suff 0) (uses 0)
      (fun _ : Rc => (1 : ℝ)) 1 pKeep heldD :=
  occupant_statement_of_parts_drawn_alone (wholeRes 0) (calibration 0) (maint 0) (suff 0) (uses 0)
    (fun _ : Dist 0 => True) (keptP 0) 1 (drawing_is_keeping_in_each_context 0) pKeep heldD
    the_occupants_protocol_draws_exactly_its_family
    every_part_of_the_occupants_family_is_drawn_alone

/-- Sentence 6: what a set of records is sufficient for does not depend on the protocol that keeps
it. -/
theorem sufficiency_carries_in_each_context (g : Fin 3) : SufficiencyCarries (maint g) (suff g) :=
  fun _ _ _ _ _ _ h => h

/-- Sentence 11 on protocols: a protocol that keeps no record bills nothing. -/
theorem a_protocol_that_keeps_nothing_bills_nothing (g : Fin 3) :
    KeepingNothingFree (wholeRes g) (calibration g) (maint g) := by
  intro p hp
  have h0 : keptP g p = ∅ := by
    apply Finset.coe_injective
    rw [Finset.coe_empty]
    exact hp
  rw [the_bill_is_the_number_of_records_kept g p, h0, Finset.card_empty, Nat.cast_zero]

/-- Sentence 13 in the family reading on file: every record a protocol keeps is needed for a nonempty
family of tested distinctions that the protocol draws in capacity. -/
theorem every_record_is_needed_for_a_tested_family (g : Fin 3) :
    EveryRecordIsNeededForATestedFamily (wholeRes g) (calibration g) (maint g) (suff g) (uses g)
      (fun _ : Dist g => True) 6 :=
  family_reading_of_drawn (wholeRes g) (calibration g) (maint g) (suff g) (uses g)
    (fun _ : Dist g => True) 6 (every_record_kept_is_drawn g) (fun p => by
      have h := in_budget g p.val
      have h' : ((calibration g (wholeRes g p) : NNReal) : ℝ) ≤ ((cap g : NNReal) : ℝ) :=
        NNReal.coe_le_coe.mpr h
      have hC : ((cap g : NNReal) : ℝ) = 6 := by
        show (((6 : NNReal) : NNReal) : ℝ) = 6
        norm_num
      rw [hC] at h'
      exact h')

/-- No word that keeps no record tells two raw states apart by whether it can follow: it can follow
every raw state. What tells raw states apart keeps a record. -/
theorem a_word_that_keeps_no_record_can_follow_every_state (g : Fin 3) (w : WordFrom Fr g)
    (hk : keptByFragments (Rec := fun _ => Rc) keptFrag g w.2 = ∅) (x : St) : InClass g x w :=
  ⟨a_word_that_keeps_no_record_runs_everywhere g w.2 hk x, in_budget g w⟩

/-! ### B07b where two sides can be gained -/

/-- The two states a gain can leave from a raw state with both sides open are different physical
objects. -/
theorem the_two_gains_leave_different_physical_objects (g : Fin 3) :
    APFB01.physicalClass (InClass g) (made g true startBoth) ≠
      APFB01.physicalClass (InClass g) (made g false startBoth) := by
  intro h
  have e := congrArg
    (APFB06.onPhysical (InClass g) (dOf g true) (each_distinction_respects g (dd g true))) h
  have e' : dOf g true (made g true startBoth) = dOf g true (made g false startBoth) := e
  simp [dOf, made, startBoth] at e'

/-- WHERE TWO SIDES CAN BE GAINED, B07b's DECLARED FORM FAILS at that binding: each gain bills the one
record it keeps, so there are two minima. -/
theorem where_two_sides_can_be_gained_the_declared_form_of_B07b_fails :
    ¬ APFB07b.BWUniqueMinimum (Interface := Fin 3 × St)
      (Configuration := fun i => APFB01.PhysicalState (InClass i.1)) gainable
      (fun _ _ => (1 : ℝ)) := by
  intro h
  obtain ⟨G, _, hG⟩ := h (0, startBoth)
  have o1 : SideOpen true startBoth.2 := Or.inl (by decide)
  have o2 : SideOpen false startBoth.2 := Or.inl (by decide)
  have h1 := hG (APFB01.physicalClass (InClass 0) (made 0 true startBoth))
    ⟨⟨true, o1, rfl⟩, fun _ _ => le_refl _⟩
  have h2 := hG (APFB01.physicalClass (InClass 0) (made 0 false startBoth))
    ⟨⟨false, o2, rfl⟩, fun _ _ => le_refl _⟩
  exact the_two_gains_leave_different_physical_objects 0 (h1.trans h2.symm)

/-- THE GUARDED FORM HOLDS, with the guard "the number is wholly on one heading of the mark": there one
side only can be gained, so there is one minimum. -/
theorem at_a_marks_own_place_the_guarded_form_of_B07b_holds :
    APFB07b.BWUniqueMinimumWhere (Interface := Fin 3 × St)
      (Configuration := fun i => APFB01.PhysicalState (InClass i.1))
      (fun i => ∃ s : Bool, SideOpen s i.2.2 ∧ ¬ SideOpen (!s) i.2.2) gainable
      (fun _ _ => (1 : ℝ)) := by
  rintro ⟨g, x⟩ ⟨s, hs, hns⟩
  refine ⟨APFB01.physicalClass (InClass g) (made g s x), ⟨⟨s, hs, rfl⟩, fun _ _ => le_refl _⟩, ?_⟩
  rintro H ⟨⟨s', hs', hH⟩, _⟩
  have e : s' = s := by
    by_contra hne
    have e2 : s' = !s := by
      cases s <;> cases s' <;> simp_all
    rw [e2] at hs'
    exact hns hs'
  rw [hH, e]

end APFOne.StillWorld
