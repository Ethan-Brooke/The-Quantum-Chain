import JointTicks

set_option autoImplicit false
set_option maxRecDepth 14000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)

namespace APFOne.SignRequirement

abbrev Task (C : NNReal) (hr : Respects C) := ↥(Retarget.domain C hr gTwo)
abbrev bare := FirstPairRecord.fullProtocol site
abbrev timed := JointTicks.asProtocol
abbrev keeper := pKeepTwo site
noncomputable abbrev carried (C : NNReal) (hr : Respects C) := (alignTwo C hr site).carried

theorem bare_records : resource gTwo bare.val = resource gTwo keeper.val :=
  bill_at_every_phase 0 site

/-- Sufficiency, the actual-use witness and the maintained-support test transfer
for each individual task when the two complete protocols keep the same records. -/
theorem membership_at_same_records (C : NNReal) (hr : Respects C)
    (p q : Pr gTwo) (records : resource gTwo p.val = resource gTwo q.val)
    (S : Finset (Task C hr)) :
    p ∈ Retarget.joints C hr gTwo S ↔ q ∈ Retarget.joints C hr gTwo S := by
  have move {u v : Pr gTwo} (e : maint gTwo u = maint gTwo v)
      (member : u ∈ Retarget.joints C hr gTwo S) : v ∈ Retarget.joints C hr gTwo S := by
    intro t ht
    obtain ⟨s,within,reads,used⟩ := member t ht
    have eq : supportOf gTwo u (Retarget.tasks C hr gTwo t) =
        supportOf gTwo v (Retarget.tasks C hr gTwo t) := by
      simp only [supportOf,e]
    exact ⟨s,e ▸ within,reads,used.trans eq⟩
  have e : maint gTwo p = maint gTwo q :=
    congrArg (fun r : Finset (Rec gTwo) => (r : Set (Rec gTwo))) records
  exact ⟨move e,move e.symm⟩

/-- Exact census, including all task families outside the selected alignment:
at these record addresses a family is served precisely when each of its
members belongs to the original carried family. -/
theorem all_families (C : NNReal) (hr : Respects C) (p : Pr gTwo)
    (records : resource gTwo p.val = resource gTwo keeper.val)
    (S : Finset (Task C hr)) :
    p ∈ Retarget.joints C hr gTwo S ↔ S ⊆ carried C hr := by
  rw [membership_at_same_records C hr p keeper records S]
  constructor
  · intro mem t ht
    let e := Retarget.tasks C hr gTwo
    obtain ⟨s,sub,sufficient,_⟩ := mem t ht
    have h : e t ∈ heldTwo site :=
      (the_occupants_protocol_draws_exactly_the_three site).2 (e t) trivial
        ⟨s,sub,sufficient,trivial⟩
    exact Finset.mem_map.mpr ⟨e t,h,e.symm_apply_apply t⟩
  · intro sub t ht
    exact InstalledUse.full_joint_with_actual_use C hr site t (sub ht)

/-- The full original task cannot use the three-unit bill for a different
choice of record addresses. Every one of the three is needed already. -/
theorem full_bill_fixes_records (C : NNReal) (hr : Respects C) (p : Pr gTwo)
    (full : p ∈ Retarget.joints C hr gTwo (carried C hr))
    (cost : calibration gTwo (resource gTwo p.val) ≤ 3) :
    resource gTwo p.val = resource gTwo keeper.val := by
  let e := Retarget.tasks C hr gTwo
  have required (d : Dist gTwo) (inc : d ∈ heldTwo site) (r : Rec gTwo)
      (reads : Reads gTwo r d.val) : r ∈ resource gTwo p.val := by
    have ht : e.symm d ∈ carried C hr := Finset.mem_map.mpr ⟨d,inc,rfl⟩
    obtain ⟨s,subset,⟨r',inSet,read⟩,_⟩ := full (e.symm d) ht
    change Reads gTwo r' (e (e.symm d)).val at read
    rw [e.apply_symm_apply] at read
    exact (a_distinction_has_one_record gTwo r' r d.val read reads) ▸ subset inSet
  have needed : resource gTwo keeper.val ⊆ resource gTwo p.val := by
    rw [ServingMotion.original_records]
    intro r h
    rcases Finset.mem_union.mp h with grid | places
    · obtain ⟨k,mem,rfl⟩ := Finset.mem_map.mp grid
      obtain rfl := Finset.mem_singleton.mp mem
      exact required (dGridTwo site) (Finset.mem_insert_self ..) _ (the_pairs_record_reads_dGridTwo site)
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp places
      exact required (dMarksTwo i) (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)) _ (the_places_record_reads_dMarksTwo i)
  have c : calibration gTwo (resource gTwo p.val) ≤ calibration gTwo (resource gTwo keeper.val) :=
    cost.trans_eq (ServingMotion.exact_bill site).symm
  change ((resource gTwo p.val).card : NNReal) ≤ ((resource gTwo keeper.val).card : NNReal) at c
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le needed
  exact_mod_cast c

/-- Even after choosing any additional family of registered tasks, if an
original three-unit full protocol can serve that family, the bare original
protocol also serves it and accepts the reversed input. The chosen bare
counter-witness is the same concrete word for every family. -/
theorem no_family_requires_rejection (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (S : Finset (Task C hr)) (p : Pr gTwo)
    (full : p ∈ Retarget.joints C hr gTwo (carried C hr))
    (cost : calibration gTwo (resource gTwo p.val) ≤ 3)
    (extra : p ∈ Retarget.joints C hr gTwo S) :
    bare ∈ Retarget.joints C hr gTwo (carried C hr) ∧
    bare ∈ Retarget.joints C hr gTwo S ∧
    resource gTwo bare.val = resource gTwo p.val ∧
    ∀ b, InClass C gTwo (JointTicks.start b) bare.val ∧
      Executes step (writeServe site) (JointTicks.start b) (ServingMotion.finish (occTwo site)) ∧
      ∀ t ∈ carried C hr, t.val (APFB01.physicalClass (InClass C gTwo) (ServingMotion.finish (occTwo site))) = true := by
  have same := bare_records.trans (full_bill_fixes_records C hr p full cost).symm
  refine ⟨(FirstPairRecord.complete_joint C hr site).2,
    (membership_at_same_records C hr bare p same S).mpr extra,same,?_⟩
  intro b
  obtain ⟨_,ran,admitted⟩ := JointTicks.bare_serves_both C hc b
  have pair := ((ServingMotion.executes_iff site (occTwo site) _).mp (ServingMotion.named_occupant_sides site).1).1
  exact ⟨admitted,ran,FamilyRepair.established C hr site _ pair⟩

/-- Fixing which full word has to execute makes a genuine positive claim.
The two words agree on every existing task family and have the same tariff.
Only the timed word has the prescribed admission domain on these two inputs. -/
theorem fixed_word_comparison (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    (∀ S : Finset (Task C hr), timed ∈ Retarget.joints C hr gTwo S ↔
      bare ∈ Retarget.joints C hr gTwo S) ∧
    resource gTwo timed.val = resource gTwo bare.val ∧
    calibration gTwo (resource gTwo timed.val) = 3 ∧
    (∀ b, InClass C gTwo (JointTicks.start b) timed.val ↔ b = true) ∧
    ∀ b, InClass C gTwo (JointTicks.start b) bare.val := by
  have same := JointTicks.resource_identical.trans bare_records.symm
  exact ⟨membership_at_same_records C hr timed bare same,same,
    JointTicks.resource_identical ▸ ServingMotion.exact_bill site,
    JointTicks.sign_selects_service C hc,fun b => (JointTicks.bare_serves_both C hc b).2.2⟩

#print axioms membership_at_same_records
#print axioms all_families
#print axioms full_bill_fixes_records
#print axioms no_family_requires_rejection
#print axioms fixed_word_comparison

end APFOne.SignRequirement
