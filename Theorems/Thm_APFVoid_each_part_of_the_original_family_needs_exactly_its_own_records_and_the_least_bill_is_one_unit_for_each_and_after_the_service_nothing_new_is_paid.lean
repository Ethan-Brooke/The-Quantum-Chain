/-
name: APFVoid_each_part_of_the_original_family_needs_exactly_its_own_records_and_the_least_bill_is_one_unit_for_each_and_after_the_service_nothing_new_is_paid
title: Each part of the original family needs exactly its own records, and the least bill is one unit for each, and after the service nothing new is paid
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. all_carried, actual_task_family, original_service: the three distinctions are the family of the original task, and the original word serves every part of it.
 2. keeper_serves, keeper_records, necessity, minimum_bill: for each part there is an original protocol that keeps just its records; every protocol that serves the part keeps them; so the least bill is so many units.
 3. delete_from_request, reuse_after_service: on the actual 310 history, a part asked for again reuses what was paid, and the whole history still costs three.
 4. party_iff, own_paid_record: so each distinction is the only party to its record, and has a paid record of its own.
note: It is on this family and room. That the occupant has to hold this family is the task given. The room is the original one of 097 or 316, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ThePartsOfTheOriginalFamilyTheirRecordsAndTheProtocolThatKeepsJustThem
import Theorems.Thm_APFVoid_after_any_original_aligned_service_four_omission_trials_and_three_cell_answers_foretell_whether_any_original_word_is_allowed
import Definitions.Def_APFVoid_SevenAnswersThatForetellWhatIsAllowedAfterTheOriginalService

set_option autoImplicit false

namespace Astra.FamilyNecessity310

open APFOne

open APFOne.TicksBeforePair (site)

open APFPaper5.K1 APFPaper1.Continuation

open Astra.SaturatedHistories (Carried record pairAddress)

private theorem key_reads (i : Index) : Reads gTwo (key i) (distinction i).val := by
  fin_cases i
  · exact the_pairs_record_reads_dGridTwo site
  · exact the_places_record_reads_dMarksTwo 0
  · exact the_places_record_reads_dMarksTwo 1

theorem key_injective : Function.Injective key := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

private theorem in_held (i : Index) : distinction i ∈ heldTwo site := by
  fin_cases i
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩)
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨1,Finset.mem_univ _,rfl⟩)

private theorem family_sub (S : Finset Index) : family S ⊆ heldTwo site := by
  intro d hd
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
  exact in_held i

theorem all_carried : family Finset.univ = heldTwo site := by
  apply Finset.Subset.antisymm (family_sub _)
  intro d hd
  rcases Finset.mem_insert.mp hd with h | h
  · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,h.symm⟩
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    fin_cases i
    · exact Finset.mem_image.mpr ⟨1,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨2,Finset.mem_univ _,rfl⟩

theorem actual_task_family (C : NNReal) (hr : Respects C) :
    (family Finset.univ).map (Retarget.tasks C hr gTwo).symm.toEmbedding =
      (alignTwo C hr site).carried := by
  rw [all_carried]
  rfl

theorem original_service (C : NNReal) (hr : Respects C) (S : Finset Index) :
    Seeker.Derivation.sameWord ∈ Retarget.joints C hr gTwo
      ((family S).map (Retarget.tasks C hr gTwo).symm.toEmbedding) ∧
    calibration gTwo (resource gTwo Seeker.Derivation.sameWord.val) = 3 := by
  have h := Seeker.Derivation.exactTask C hr
  refine ⟨(h.2.2.2 _).mpr ?_,h.2.2.1⟩
  change _ ⊆ (heldTwo site).map _
  exact Finset.map_subset_map.mpr (family_sub S)

theorem keeper_serves (S : Finset Index) : serves (keeper S) S := by
  intro d hd
  apply (drawing_with_actual_use_is_drawing_with_use_met_by_fiat gTwo (keeper S) d).mpr
  exact (the_protocol_of_a_part_draws_exactly_that_part_where_the_coupled_step_lives
    site (family S) (family_sub S)).1 d hd

theorem keeper_records (S : Finset Index) :
    resource gTwo (keeper S).val = S.image key := by
  ext r
  change r ∈ maint gTwo (keeper S) ↔ _
  unfold keeper
  rw [what_a_protocol_of_parts_keeps_where_the_coupled_step_lives]
  constructor
  · rintro (⟨grid,rfl⟩ | ⟨j,hj,rfl⟩)
    · obtain ⟨i,hi,h⟩ := Finset.mem_image.mp (of_decide_eq_true grid)
      exact Finset.mem_image.mpr ⟨i,hi,a_distinction_has_one_record gTwo _ _ _ (key_reads i)
        (by rw [h]; exact the_pairs_record_reads_dGridTwo site)⟩
    · obtain ⟨i,hi,h⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).2
      exact Finset.mem_image.mpr ⟨i,hi,a_distinction_has_one_record gTwo _ _ _ (key_reads i)
        (by rw [h]; exact the_places_record_reads_dMarksTwo j)⟩
  · intro hr
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    have hd : distinction i ∈ family S := Finset.mem_image_of_mem _ hi
    fin_cases i
    · exact Or.inl ⟨decide_eq_true hd,rfl⟩
    · exact Or.inr ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩,rfl⟩
    · exact Or.inr ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩,rfl⟩

/-- A serving protocol can have extras. Each requested record is forced on
    every such protocol, and the parts protocol attains this bound exactly. -/
theorem necessity (S : Finset Index) : needs S = ↑(S.image key) := by
  ext r
  constructor
  · intro needed
    have kept := needed (keeper S) (keeper_serves S)
    change r ∈ resource gTwo (keeper S).val at kept
    rwa [keeper_records] at kept
  · intro hr q served
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨σ,hσ,⟨r,hr,reads⟩,_⟩ := served (distinction i) (Finset.mem_image_of_mem _ hi)
    have eq := a_distinction_has_one_record gTwo r (key i) _ reads (key_reads i)
    exact eq ▸ hσ hr

theorem minimum_bill (S : Finset Index) :
    serves (keeper S) S ∧ calibration gTwo (resource gTwo (keeper S).val) = (S.card : NNReal) ∧
      ∀ q : Pr gTwo, serves q S → (S.card : NNReal) ≤ calibration gTwo (resource gTwo q.val) := by
  refine ⟨keeper_serves S,?_,?_⟩
  · change (((resource gTwo (keeper S).val).card : ℕ) : NNReal) = _
    rw [keeper_records,Finset.card_image_of_injective _ key_injective]
  · intro q served
    change (S.card : NNReal) ≤ (((resource gTwo q.val).card : ℕ) : NNReal)
    rw [Nat.cast_le,← Finset.card_image_of_injective S key_injective]
    apply Finset.card_le_card
    intro r hr
    have needed : r ∈ needs S := by rw [necessity]; exact hr
    exact needed q served

private theorem full_keys : Seeker.Dispatch.keys = Finset.univ.image key := by
  change resource gTwo (pKeepTwo site).val = _
  rw [ServingMotion.original_records]
  decide

open APFOne.FirstPairRecord (start)

open Seeker.Probes310 (extend word)

/-- Keep the actual 310 history fixed while changing the task request. -/
theorem delete_from_request (e : Bool) (m : Seeker.Contact.Memory)
    (p : Seeker.Probes310.Headings) (l : List Seeker.RingTest.D) (i : Index) :
    let ledger := PredictorBoundary310.readKeys (start site e m) (extend (word p) l)
    needs Finset.univ = (ledger : Set (Rec gTwo)) ∧
    needs (Finset.univ.erase i) = ↑(ledger.erase (key i)) ∧
    key i ∈ ledger ∧ key i ∉ needs (Finset.univ.erase i) ∧
    calibration gTwo (resource gTwo (keeper (Finset.univ.erase i)).val) = 2 := by
  intro ledger
  have eq : ledger = Finset.univ.image key :=
    (PredictorBoundary310.service_readback e m p l).2.2.2.1.trans full_keys
  rw [eq,necessity,necessity,Finset.image_erase key_injective]
  refine ⟨rfl,rfl,Finset.mem_image_of_mem _ (Finset.mem_univ _),?_,?_⟩
  · exact Finset.notMem_erase _ _
  · rw [(minimum_bill _).2.1]
    fin_cases i <;> rfl

private theorem parts_at_cut (z : Seeker.Probes310.Headings) (grid : Bool)
    (H : Finset SaturatedHistories.Place) :
    ∃ t, Executes step (pPartTwo site grid H).val.2 (Seeker.Probes310.cut z) t := by
  have lit : (Seeker.Probes310.cut z).1.1 pairAddress = true := by
    change decide (pairAddress = pairAddress) = true
    simp
  cases grid
  · exact ⟨_,⟨_,⟨trivial,rfl⟩,rfl⟩⟩
  · exact ⟨_,⟨_,⟨lit,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩⟩

/-- Launching a parts protocol as a continuation of an already paid history
    reuses its addresses. The entire history still costs three units. -/
theorem reuse_after_service (e : Bool) (m : Seeker.Contact.Memory)
    (p : Seeker.Probes310.Headings) (l : List Seeker.RingTest.D) (S : Finset Index) :
    let s := start site e m
    let w := extend (word p) l
    Seeker.Probes310.paid 1 s w (keeper S).val ∧
      calibration gTwo (PredictorBoundary310.readKeys s w ∪ resource gTwo (keeper S).val) = 3 := by
  intro s w
  have h := PredictorBoundary310.service_readback e m p l
  have sub : resource gTwo (keeper S).val ⊆ PredictorBoundary310.readKeys s w := by
    rw [keeper_records,h.2.2.2.1,full_keys]
    exact Finset.image_subset_image (Finset.subset_univ S)
  have bill : calibration gTwo (PredictorBoundary310.readKeys s w ∪ resource gTwo (keeper S).val) = 3 := by
    rw [Finset.union_eq_left.mpr sub,h.2.2.2.1]
    exact ServingMotion.exact_bill site
  refine ⟨(h.2.2.2.2.1 _).mpr ⟨parts_at_cut _ _ _,?_⟩,bill⟩
  rw [bill]
  change (3 : NNReal) ≤ 1 + ((1 + 1 : ℕ) : NNReal)
  norm_num

private theorem keeps_iff (S : Finset Index) (r : Rec gTwo) :
    keeps S r = true ↔ r ∈ S.image key := by
  classical
  change decide (r ∈ needs S) = true ↔ _
  rw [decide_eq_true_eq,necessity]
  rfl

theorem party_iff (i : Index) (r : Rec gTwo) : PartyTo keeps i r ↔ key i = r := by
  constructor
  · rintro ⟨S,added,absent⟩
    have hr := (keeps_iff _ _).mp added
    rw [Finset.image_insert] at hr
    rcases Finset.mem_insert.mp hr with eq | old
    · exact eq.symm
    · have present := (keeps_iff _ _).mpr old
      simp [absent] at present
  · rintro rfl
    refine ⟨∅,(keeps_iff _ _).mpr (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)),?_⟩
    cases h : keeps ∅ (key i) with
    | false => rfl
    | true => simpa using (keeps_iff _ _).mp h

theorem own_paid_record (ε : ℝ) (pos : 0 < ε) :
    SourceHasOwnPaidRecord (fun _ : Rec gTwo => ε) (maint gTwo) (suff gTwo)
      (usesActual gTwo) distinction := by
  intro i
  refine ⟨key i,pos,?_,?_⟩
  · have h : key i ∈ needs {i} := by rw [necessity]; simp
    simpa [needs,family] using h
  · change key i ∉ needs (Finset.univ.erase i)
    rw [necessity,Finset.image_erase key_injective]
    exact Finset.notMem_erase _ _

end Astra.FamilyNecessity310
