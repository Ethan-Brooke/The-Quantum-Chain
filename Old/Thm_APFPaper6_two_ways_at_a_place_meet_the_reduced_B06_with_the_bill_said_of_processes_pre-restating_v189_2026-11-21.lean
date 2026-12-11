/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_two_ways_at_a_place_meet_the_reduced_B06_with_the_bill_said_of_processes
title: Two ways at a place, as a world with records, meet the reduced B06 with its seventh sentence said of every process, with every distinction of a context counted as tested and one unit a record
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. This seat's Def_APFPaper6_TwoWaysWorld and
 Thm_APFPaper6_two_ways_at_a_place_as_a_world_with_records (pass 88): the world, and of the theorem
 file the statements of in_budget and a_word_that_keeps_no_record_leaves_the_records, which are used.
 This seat's files for the one-place world (passes 86, 87, 96, 97), which the proofs here follow step
 for step. Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes (pass 97) and the six theorems on
 a renaming of the distinctions (pass 96).
status: PROVED of SUPPLIED data (Def_APFPaper6_TwoWaysSourceData). A consistency statement: the form
 has a world with two ways in it. SUPPLIED and not ruled: every distinction of a context counts as
 tested; epsilon is one unit in every context; and every choice the source-data file lists.
consumes_inputs: none as hypotheses.
statement:
 - (a_reading_can_follow_iff, each_distinction_respects) what can follow tells the records of the
   present marks apart, so each distinction is a function of the physical object.
 - (every_distinction_is_of_a_way_and_a_side, the_record_a_distinction_needs,
   the_record_tells_the_distinction, what_a_reading_word_keeps, a_protocol_draws_iff)
 - (one_record_each_in_each_context, every_record_kept_is_drawn, the_empty_protocol_draws_nothing,
   the_occupants_protocol_draws_exactly_its_family,
   every_part_of_the_occupants_family_is_drawn_alone) sentences 5, 6, 8 and 9, of the world's own
   distinctions.
 - (a_task_is_carried_iff_its_distinction_is_held, every_word_bills_one_unit_a_record,
   a_closed_word_that_keeps_no_record_changes_no_distinction_of_its_context)
 - (two_ways_at_a_place_meet_the_proposed_form_with_the_bill_said_of_processes) the form holds.
not claimed: that the form is faithful to the sentences or is a declared form; anything about the
 tie, which this world does not have; anything on the grid; the other seven declared forms for this
 world. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APFPaper6_TwoWaysSourceData
import Definitions.Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes
import Theorems.Thm_APFB06_the_typings_of_the_reduced_B06_are_carried_along_a_renaming_of_the_distinctions
import Theorems.Thm_APFPaper6_two_ways_at_a_place_as_a_world_with_records

set_option autoImplicit false
open APFPaper1.Continuation APFPaper1.Source APFPaper5.K1 APFPaper6.TurnRule3

namespace APFPaper6.TwoWays

/-! ### What can follow tells the records of the present marks apart -/

/-- A reading of a record of a present mark can follow a raw state exactly when that record reads
true there. -/
theorem a_reading_can_follow_iff (c : Ctx) (w s : Bool) (x : St) :
    InClass c x ⟨c, Word.single (Fr.rd c w s)⟩ ↔ x.1 (recOf w c s) = true := by
  constructor
  · rintro ⟨⟨_, _, ⟨h1, _⟩, _⟩, _⟩
    exact h1
  · intro h
    exact ⟨⟨x, x, ⟨h, rfl⟩, rfl⟩, in_budget _ _⟩

/-- Each distinction of each context is fixed by what can follow. -/
theorem each_distinction_respects : Respects := by
  intro c D x y h
  obtain ⟨f, ⟨⟨w, s⟩, rfl⟩⟩ := D
  have e : InClass c x ⟨c, Word.single (Fr.rd c w s)⟩ =
      InClass c y ⟨c, Word.single (Fr.rd c w s)⟩ := congrFun h _
  have hxy : (x.1 (recOf w c s) = true) ↔ (y.1 (recOf w c s) = true) :=
    (a_reading_can_follow_iff c w s x).symm.trans
      ((iff_of_eq e).trans (a_reading_can_follow_iff c w s y))
  show x.1 (recOf w c s) = y.1 (recOf w c s)
  exact Bool.eq_iff_iff.mpr hxy

/-! ### The distinctions and their records -/

theorem every_distinction_is_of_a_way_and_a_side (c : Ctx) (D : Dist c) :
    ∃ d : Bool × Bool, D = dd c d := by
  obtain ⟨f, ⟨d, rfl⟩⟩ := D
  exact ⟨d, rfl⟩

theorem the_record_a_distinction_needs (c : Ctx) (d : Bool × Bool) :
    recOfD c (dd c d) = recOf d.1 c d.2 := rfl

/-- Two distinctions of a context with the same record are the same. -/
theorem the_record_tells_the_distinction (c : Ctx) (d d' : Bool × Bool)
    (h : recOf d.1 c d.2 = recOf d'.1 c d'.2) : d = d' := by
  have h1 : d.1 = d'.1 := congrArg (fun r : Rc => r.1) h
  have h2 : d.2 = d'.2 := congrArg (fun r : Rc => r.2.2) h
  exact Prod.ext h1 h2

theorem what_a_reading_word_keeps (k c : Ctx) (l : List (Bool × Bool)) :
    keptByFragments (Rec := fun _ => Rc) keptFrag k (readW c l) =
      l.toFinset.image (fun d => recOf d.1 c d.2) := by
  induction l with
  | nil =>
    show (∅ : Finset Rc) = _
    simp
  | cons d l ih =>
    show ({recOf d.1 c d.2} : Finset Rc) ∪
      keptByFragments (Rec := fun _ => Rc) keptFrag k (readW c l) = _
    rw [ih, List.toFinset_cons, Finset.image_insert, Finset.insert_eq]

/-- A protocol draws a distinction exactly when it keeps the distinction's record. -/
theorem a_protocol_draws_iff (c : Ctx) (p : Pr c) (D : Dist c) :
    (∃ sigma : Set Rc, sigma ⊆ maint c p ∧ suff c p sigma D ∧ uses c p D sigma) ↔
      recOfD c D ∈ maint c p := by
  constructor
  · rintro ⟨sigma, hs, hd, _⟩
    exact hs hd
  · intro h
    exact ⟨maint c p, fun _ hr => hr, h, trivial⟩

/-! ### Sentences 5, 6, 8 and 9, of the world's own distinctions -/

theorem one_record_each_in_each_context (c : Ctx) :
    OneRecordEach (maint c) (suff c) (uses c) := by
  refine ⟨fun D => {recOfD c D}, fun p D => ?_⟩
  exact (a_protocol_draws_iff c p D).trans
    ⟨fun h r hr => by rw [Set.mem_singleton_iff.mp hr]; exact h, fun h => h (Set.mem_singleton _)⟩

/-- Every record a protocol keeps is the record of a distinction of its context that it draws. -/
theorem every_record_kept_is_drawn (c : Ctx) :
    EveryRecordIsDrawn (maint c) (suff c) (uses c) (fun _ : Dist c => True) := by
  intro p r hr
  obtain ⟨d, rfl⟩ := p.property r (Finset.mem_coe.mp hr)
  have hr' : recOfD c (dd c d) ∈ maint c p := hr
  refine ⟨{dd c d}, Finset.singleton_nonempty _, fun _ _ => trivial, fun D hD => ?_, ?_⟩
  · rw [Finset.mem_singleton.mp hD]
    exact (a_protocol_draws_iff c p (dd c d)).mpr hr'
  · show ∀ q : Pr c, SourceServes (maint c) (suff c) (uses c) q {dd c d} →
      recOf d.1 c d.2 ∈ maint c q
    intro q hq
    exact (a_protocol_draws_iff c q (dd c d)).mp (hq (dd c d) (Finset.mem_singleton_self _))

/-- In every context some protocol draws no distinction: the word that does nothing. -/
theorem the_empty_protocol_draws_nothing (c : Ctx) :
    DrawsExactly (maint c) (suff c) (uses c) (fun _ : Dist c => True) (pOf c []) ∅ := by
  refine ⟨fun D hD => absurd hD (Finset.notMem_empty D), fun D _ hdraw => ?_⟩
  have h : recOfD c D ∈ maint c (pOf c []) := (a_protocol_draws_iff c (pOf c []) D).mp hdraw
  have h2 : recOfD c D ∈ (∅ : Finset Rc) := Finset.mem_coe.mp h
  exact absurd h2 (Finset.notMem_empty _)

/-- The occupant's protocol draws exactly the occupant's family. -/
theorem the_occupants_protocol_draws_exactly_its_family :
    DrawsExactly (maint (0, 0)) (suff (0, 0)) (uses (0, 0)) (fun _ : Dist (0, 0) => True) pKeep
      heldD := by
  refine ⟨fun D hD => ?_, fun D _ hdraw => ?_⟩
  · rw [Finset.mem_singleton.mp hD]
    refine (a_protocol_draws_iff (0, 0) pKeep (dd (0, 0) (true, true))).mpr ?_
    show recOf true (0, 0) true ∈ (↑(({recOf true (0, 0) true} : Finset Rc) ∪ ∅) : Set Rc)
    rw [Finset.union_empty]
    exact Finset.mem_coe.mpr (Finset.mem_singleton_self _)
  · have h : recOfD (0, 0) D ∈ (({recOf true (0, 0) true} : Finset Rc) ∪ ∅) :=
      Finset.mem_coe.mp ((a_protocol_draws_iff (0, 0) pKeep D).mp hdraw)
    rw [Finset.union_empty, Finset.mem_singleton] at h
    obtain ⟨d, rfl⟩ := every_distinction_is_of_a_way_and_a_side (0, 0) D
    have e : d = (true, true) := the_record_tells_the_distinction (0, 0) d (true, true) h
    rw [e]
    exact Finset.mem_singleton_self _

/-- Every part of the occupant's family, the empty part included, is drawn alone by a protocol. -/
theorem every_part_of_the_occupants_family_is_drawn_alone :
    EveryPartDrawnAlone (maint (0, 0)) (suff (0, 0)) (uses (0, 0)) (fun _ : Dist (0, 0) => True)
      heldD := by
  intro S hS
  by_cases h : dd (0, 0) (true, true) ∈ S
  · have hSe : S = heldD := by
      apply Finset.Subset.antisymm hS
      intro D hD
      rw [Finset.mem_singleton.mp hD]
      exact h
    rw [hSe]
    exact ⟨pKeep, the_occupants_protocol_draws_exactly_its_family⟩
  · have hSe : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro D hD
      have hD' : D = dd (0, 0) (true, true) := Finset.mem_singleton.mp (hS hD)
      rw [hD'] at hD
      exact h hD
    rw [hSe]
    exact ⟨pOf (0, 0) [], the_empty_protocol_draws_nothing (0, 0)⟩

/-! ### The form -/

/-- A task of B06 is in the occupant's carried family exactly when the distinction it names is in
the family the occupant holds. -/
theorem a_task_is_carried_iff_its_distinction_is_held
    (t : APFB06.Task (InClass (0, 0))
      (APFB06.physicalDomain (InClass (0, 0)) (Delta (0, 0)) (each_distinction_respects (0, 0)))) :
    t ∈ (alignA each_distinction_respects).carried ↔
      APFB06.taskEquiv (InClass (0, 0)) (Delta (0, 0)) (each_distinction_respects (0, 0)) t ∈
        heldD := by
  constructor
  · intro ht
    obtain ⟨D, hD, rfl⟩ := Finset.mem_map.mp ht
    show (APFB06.taskEquiv (InClass (0, 0)) (Delta (0, 0)) (each_distinction_respects (0, 0)))
      ((APFB06.taskEquiv (InClass (0, 0)) (Delta (0, 0))
        (each_distinction_respects (0, 0))).symm D) ∈ heldD
    rw [Equiv.apply_symm_apply]
    exact hD
  · intro ht
    exact Finset.mem_map.mpr
      ⟨APFB06.taskEquiv (InClass (0, 0)) (Delta (0, 0)) (each_distinction_respects (0, 0)) t, ht,
        Equiv.symm_apply_apply _ t⟩

/-- Every word of this world, protocol or not, bills one unit for each record its fragments keep. -/
theorem every_word_bills_one_unit_a_record (c : Ctx) (w : WordFrom Fr c) :
    ((calibration c (resource c w) : NNReal) : ℝ) =
      1 * ((keptByFragments (Rec := fun _ => Rc) keptFrag c w.2).card : ℝ) := by
  show ((((keptByFragments (Rec := fun _ => Rc) keptFrag c w.2).card : ℕ) : NNReal) : ℝ) =
    1 * (((keptByFragments (Rec := fun _ => Rc) keptFrag c w.2).card : ℕ) : ℝ)
  simp

/-- A word that begins and ends in a context and keeps no record changes how no distinction of that
context's domain reads. -/
theorem a_closed_word_that_keeps_no_record_changes_no_distinction_of_its_context (c : Ctx)
    (W : Word Fr c c) (x y : St)
    (hk : keptByFragments (Rec := fun _ => Rc) keptFrag c W = ∅) (hex : Executes step W x y)
    (f : APFB01.PhysicalState (InClass c) → Bool)
    (hf : f ∈ APFB06.physicalDomain (InClass c) (Delta c) (each_distinction_respects c)) :
    f (APFB01.physicalClass (InClass c) y) = f (APFB01.physicalClass (InClass c) x) := by
  obtain ⟨D, rfl⟩ := hf
  have h : y.1 = x.1 := a_word_that_keeps_no_record_leaves_the_records c W hk x y hex
  obtain ⟨g, ⟨d, rfl⟩⟩ := D
  show y.1 (recOf d.1 c d.2) = x.1 (recOf d.1 c d.2)
  rw [h]

/-- Two ways at a place meet the reduced B06 with the bill said of every process. -/
theorem two_ways_at_a_place_meet_the_proposed_form_with_the_bill_said_of_processes :
    APFB06.AmendedB06_proposed_bill_on_processes (Record := fun _ => Rc) step resource calibration
      cap (fun c => APFB06.physicalDomain (InClass c) (Delta c) (each_distinction_respects c))
      protocols
      (fun c => APFB06.extensionalJoint (maint c)
        (fun p s t => suff c p s
          (APFB06.taskEquiv (InClass c) (Delta c) (each_distinction_respects c) t))
        (fun p t s => uses c p
          (APFB06.taskEquiv (InClass c) (Delta c) (each_distinction_respects c) t) s))
      (actualJoint each_distinction_respects) keptFrag
      (fun c p s t => suff c p s
        (APFB06.taskEquiv (InClass c) (Delta c) (each_distinction_respects c) t))
      (fun c p t s => uses c p
        (APFB06.taskEquiv (InClass c) (Delta c) (each_distinction_respects c) t) s)
      (fun _ _ => True) (fun _ => 1) := by
  have hdraw : DrawsExactly (maint (0, 0))
      (fun p s t => suff (0, 0) p s
        (APFB06.taskEquiv (InClass (0, 0)) (Delta (0, 0)) (each_distinction_respects (0, 0)) t))
      (fun p t s => uses (0, 0) p
        (APFB06.taskEquiv (InClass (0, 0)) (Delta (0, 0)) (each_distinction_respects (0, 0)) t) s)
      (fun _ => True) pKeep (alignA each_distinction_respects).carried :=
    APFB06.drawing_exactly_is_carried_along_a_renaming
      (APFB06.taskEquiv (InClass (0, 0)) (Delta (0, 0)) (each_distinction_respects (0, 0)))
      (maint (0, 0)) (suff (0, 0)) (uses (0, 0)) (fun _ : Dist (0, 0) => True) pKeep _ heldD
      a_task_is_carried_iff_its_distinction_is_held the_occupants_protocol_draws_exactly_its_family
  have hparts : EveryPartDrawnAlone (maint (0, 0))
      (fun p s t => suff (0, 0) p s
        (APFB06.taskEquiv (InClass (0, 0)) (Delta (0, 0)) (each_distinction_respects (0, 0)) t))
      (fun p t s => uses (0, 0) p
        (APFB06.taskEquiv (InClass (0, 0)) (Delta (0, 0)) (each_distinction_respects (0, 0)) t) s)
      (fun _ => True) (alignA each_distinction_respects).carried :=
    APFB06.every_part_drawn_alone_is_carried_along_a_renaming
      (APFB06.taskEquiv (InClass (0, 0)) (Delta (0, 0)) (each_distinction_respects (0, 0)))
      (maint (0, 0)) (suff (0, 0)) (uses (0, 0)) (fun _ : Dist (0, 0) => True) _ heldD
      a_task_is_carried_iff_its_distinction_is_held
      every_part_of_the_occupants_family_is_drawn_alone
  have hserve : pKeep ∈ APFB06.extensionalJoint (maint (0, 0))
      (fun p s t => suff (0, 0) p s
        (APFB06.taskEquiv (InClass (0, 0)) (Delta (0, 0)) (each_distinction_respects (0, 0)) t))
      (fun p t s => uses (0, 0) p
        (APFB06.taskEquiv (InClass (0, 0)) (Delta (0, 0)) (each_distinction_respects (0, 0)) t) s)
      (alignA each_distinction_respects).carried := hdraw.1
  have hb : calibration (0, 0) (resource (0, 0) pKeep.val) ≤ cap (0, 0) := in_budget (0, 0) pKeep.val
  have hruns : occ.1 (recOf true (0, 0) true) = true := by
    show decide (recOf true (0, 0) true = recOf true (0, 0) true) = true
    exact decide_eq_true rfl
  refine ⟨⟨⟨(0, 0), alignA each_distinction_respects⟩, Set.mem_singleton _, ?_, ?_, pKeep, hserve,
    ⟨occ, ⟨⟨occ, occ, ⟨hruns, rfl⟩, rfl⟩, in_budget _ _⟩⟩, hdraw, hparts⟩, fun c => ⟨?_, ?_,
    one_pos, every_word_bills_one_unit_a_record c, pOf c [], ?_⟩, fun c W x y hk hex f hf =>
    a_closed_word_that_keeps_no_record_changes_no_distinction_of_its_context c W x y hk hex f hf⟩
  · exact Finset.map_nonempty.mpr ⟨dd (0, 0) (true, true), Finset.mem_singleton_self _⟩
  · refine le_trans (sInf_le ⟨pKeep, hserve, rfl⟩) ?_
    exact ENNReal.coe_le_coe.mpr hb
  · exact APFB06.one_record_each_is_carried_along_a_renaming
      (APFB06.taskEquiv (InClass c) (Delta c) (each_distinction_respects c)) (maint c) (suff c)
      (uses c) (one_record_each_in_each_context c)
  · exact APFB06.every_record_drawn_is_carried_along_a_renaming
      (APFB06.taskEquiv (InClass c) (Delta c) (each_distinction_respects c)) (maint c) (suff c)
      (uses c) (fun _ : Dist c => True) (every_record_kept_is_drawn c)
  · exact APFB06.drawing_exactly_is_carried_along_a_renaming
      (APFB06.taskEquiv (InClass c) (Delta c) (each_distinction_respects c)) (maint c) (suff c)
      (uses c) (fun _ : Dist c => True) (pOf c []) ∅ ∅
      (fun t => ⟨fun h => absurd h (Finset.notMem_empty t),
        fun h => absurd h (Finset.notMem_empty _)⟩)
      (the_empty_protocol_draws_nothing c)

end APFPaper6.TwoWays
