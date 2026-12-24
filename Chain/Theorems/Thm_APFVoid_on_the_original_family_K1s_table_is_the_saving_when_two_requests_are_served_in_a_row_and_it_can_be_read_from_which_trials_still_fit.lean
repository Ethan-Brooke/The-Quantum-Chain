/-
name: APFVoid_on_the_original_family_K1s_table_is_the_saving_when_two_requests_are_served_in_a_row_and_it_can_be_read_from_which_trials_still_fit
title: On the original family K1's table is the saving when two requests are served in a row, and it can be read from which trials still fit
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. allRequired, unionRequired, smallServes, smallNeeds: what every serving protocol keeps for a part, and for two together.
 2. tableEntry, finiteK1: the party table is one unit on the diagonal and nought off it, so K1's three conditions hold on it.
 3. originalWord, paidSerial, measured, scoreFromBills, exchange, addDisjoint: two requests in a row pay for their records once, and what is saved is the table's value at the two.
 4. readRequest, readSerial, fromContinuations: the same got from trials that fit or not. distinguishRequests, samePreparation: the eight requests are eight classes of paid futures, and the score goes by the class.
note: The requests are parts of one carried family, and not signed members. So oriented multiplicity is not touched, and K1's end is that of record 253. The room is the original one of 097 or 316, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoRequestsServedInARowAndWhatIsSaved
import Theorems.Thm_APFVoid_each_part_of_the_original_family_needs_exactly_its_own_records_and_the_least_bill_is_one_unit_for_each_and_after_the_service_nothing_new_is_paid
import Definitions.Def_APFVoid_ThePartsOfTheOriginalFamilyTheirRecordsAndTheProtocolThatKeepsJustThem

set_option autoImplicit false

namespace Astra.JointRequestK1

open APFOne APFPaper1.Continuation APFPaper5.K1

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.TicksBeforePair (site)

open Astra.FamilyNecessity310 (Index key distinction family keeper necessity key_injective)

open Astra.SaturatedHistories (pairAddress parts)

/-- Apply the original exact-family keeper to K1's quantifier over every serving protocol. -/
theorem allRequired (a : GCtx) (b : MCtx) (rows : RowsKeepTheirOwn b)
    (S : Finset (Dist (a,b))) :
    required (a,b) S = ↑(S.image (recOfD (a,b))) := by
  classical
  obtain ⟨p,ledger,served⟩ := every_family_has_a_protocol_that_keeps_what_it_needs a b rows S
  have paid : maint (a,b) p = ↑(S.image (recOfD (a,b))) := by
    change ((keptByFragments (Rec := Rec) keptFrag (a,b) p.val.2 : Finset _) : Set (Rec (a,b))) = _
    rw [ledger]
    ext r
    simp [APFOne.fam,eq_comm]
  ext r
  constructor
  · intro h
    rw [← paid]
    exact h p fun d hd => (drawing_with_actual_use_is_drawing_with_use_met_by_fiat _ p d).mpr
      (served d hd)
  · rintro (hr : r ∈ S.image (recOfD (a,b))) q hq
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨σ,sub,⟨k,hk,read⟩,_⟩ := hq d hd
    exact (a_distinction_has_one_record _ k _ _ read
      (the_record_of_a_distinction_reads_it _ d)) ▸ sub hk

theorem unionRequired (S T : Finset (Dist gTwo)) :
    required gTwo (S ∪ T) = required gTwo S ∪ required gTwo T := by
  classical
  simp only [allRequired _ _ the_two_modulators_rows_keep_their_own_places,Finset.image_union,
    Finset.coe_union]

private theorem readsKey (i : Index) : Reads gTwo (key i) (distinction i).val := by
  fin_cases i
  · exact the_pairs_record_reads_dGridTwo site
  · exact the_places_record_reads_dMarksTwo 0
  · exact the_places_record_reads_dMarksTwo 1

theorem smallServes (q : Pr gTwo) (S : Finset Index) :
    SourceServes smallMaint smallSuff smallUse q S ↔ FamilyNecessity310.serves q S := by
  constructor
  · intro h d hd
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨A,sub,sufficient,used⟩ := h i hi
    exact ⟨key '' A,fun _ ⟨j,hj,eq⟩ => eq ▸ sub hj,sufficient,used⟩
  · intro h i hi
    obtain ⟨σ,sub,⟨k,hk,read⟩,_⟩ := h _ (Finset.mem_image_of_mem _ hi)
    have present : key i ∈ maint gTwo q :=
      (a_distinction_has_one_record _ k _ _ read (readsKey i)) ▸ sub hk
    refine ⟨{i},fun j hji => Set.mem_singleton_iff.mp hji ▸ present,
      ⟨key i,⟨i,Set.mem_singleton i,rfl⟩,readsKey i⟩,?_⟩
    change key '' {i} = supportOf gTwo q (distinction i)
    rw [Set.image_singleton]
    ext r
    constructor
    · rintro (rfl : r = key i)
      exact ⟨present,readsKey i⟩
    · intro ⟨_,hr⟩
      exact a_distinction_has_one_record _ r _ _ hr (readsKey i)

theorem smallNeeds (S : Finset Index) : sourceNeeds smallMaint smallSuff smallUse S = ↑S := by
  ext i
  have h : i ∈ sourceNeeds smallMaint smallSuff smallUse S ↔
      key i ∈ FamilyNecessity310.needs S :=
    ⟨fun k q hq => k q ((smallServes q S).mpr hq),
     fun k q hq => k q ((smallServes q S).mp hq)⟩
  rw [h,necessity]
  simp [key_injective.eq_iff]

private theorem keepsTrue (S : Finset Index) (i : Index) :
    sourceKeeps smallMaint smallSuff smallUse id S i = true ↔ i ∈ S := by
  classical
  simp [sourceKeeps,smallNeeds]

private theorem party (i j : Index) :
    PartyTo (sourceKeeps smallMaint smallSuff smallUse id) i j ↔ j = i := by
  constructor
  · rintro ⟨S,a,b⟩
    rcases Finset.mem_insert.mp ((keepsTrue _ _).mp a) with eq | old
    · exact eq
    · rw [(keepsTrue _ _).mpr old] at b
      contradiction
  · rintro rfl
    refine ⟨∅,(keepsTrue _ _).mpr (Finset.mem_insert_self _ _),?_⟩
    cases h : sourceKeeps smallMaint smallSuff smallUse id ∅ j
    · rfl
    · exact (Finset.notMem_empty _ ((keepsTrue _ _).mp h)).elim

theorem tableEntry (ε : ℝ) (i j : Index) : table ε i j = if i = j then ε else 0 := by
  classical
  simp [table,sourcePartyScore,partyScore,atomTable,partyMark,party,ind,mul_ite]
  by_cases h : i = j <;> simp [h,eq_comm]

theorem finiteK1 (ε : ℝ) (pos : 0 < ε) :
    IsBilinear (VP := Index → ℝ) (VE := Index → ℝ) (tableForm (table ε)) ∧
    IsNondegenerate (VP := Index → ℝ) (VE := Index → ℝ) (tableForm (table ε)) ∧
    FaithfulNonnegDiagonal (tableForm (table ε)) (LinearEquiv.refl ℝ (Index → ℝ)) := by
  have own : SourceHasOwnPaidRecord (fun _ : Index => ε) smallMaint smallSuff smallUse id := by
    intro i
    refine ⟨i,pos,?_,?_⟩ <;> simp [smallNeeds]
  have kin := source_own_record_family_meets_all_of_K1_with_identity_exchange
    (fun _ : Index => ε) (fun _ => pos.le) smallMaint smallSuff smallUse id own
  exact ⟨kin.2.1,kin.2.2.1,kin.2.2.2.1⟩

theorem originalWord (S : Finset Index) : (keeper S).val = ⟨gTwo,request S⟩ := by
  unfold keeper request
  cases decide (dGridTwo site ∈ family S) <;> rfl

private theorem charged (S : Finset Index) : charge (request S) = S.image key := by
  have h := FamilyNecessity310.keeper_records S
  rw [originalWord] at h
  exact h

private theorem advance (S : Finset Index) (x : St gTwo) (h : x.1.1 pairAddress = true) :
    ∃ y, Executes step (request S) x y ∧ y.1 = x.1 := by
  unfold request
  cases decide (dGridTwo site ∈ family S)
  · exact ⟨_,⟨_,⟨trivial,rfl⟩,rfl⟩,rfl⟩
  · exact ⟨_,⟨x,⟨h,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,rfl⟩

theorem paidSerial (S T : Finset Index) :
    (∃ z, Executes step (serial S T) (occTwo site) z ∧ z.1 = (occTwo site).1) ∧
    Fixed097.fits (serial S T) ∧ charge (serial S T) = (S ∪ T).image key := by
  classical
  have lit : (occTwo site).1.1 pairAddress = true := by
    change decide (pairAddress = pairAddress) = true
    simp
  obtain ⟨y,hy,gy⟩ := advance S _ lit
  obtain ⟨z,hz,gz⟩ := advance T y (by rw [gy]; exact lit)
  have exe := (executes_append step _ _ _ _).mpr ⟨y,hy,hz⟩
  have bill : charge (serial S T) = (S ∪ T).image key := by
    rw [serial,charge_append,charged,charged,Finset.image_union]
  refine ⟨⟨z,exe,gz.trans gy⟩,(Fixed097.fits_iff _).mpr ⟨⟨z,exe⟩,?_⟩,bill⟩
  rw [bill,Finset.card_image_of_injective _ key_injective]
  exact Finset.card_le_univ _

theorem measured (ε : ℝ) (S T : Finset Index) : saving ε S T = ε * (S ∩ T).card := by
  unfold saving price
  rw [charged,charged,(paidSerial S T).2.2]
  simp only [Finset.card_image_of_injective _ key_injective]
  have h : ((S ∪ T).card : ℝ) + (S ∩ T).card = S.card + T.card := by
    exact_mod_cast Finset.card_union_add_card_inter S T
  rw [← mul_add,← h,mul_add]
  ring

theorem scoreFromBills (ε : ℝ) (S T : Finset Index) :
    tableForm (table ε) (indicator S) (indicator T) = saving ε S T := by
  classical
  rw [measured]
  unfold tableForm
  simp only [tableEntry,mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  calc
    _ = ∑ i : Index, if i ∈ S ∩ T then ε else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [indicator,hs,ht]
    _ = ∑ i ∈ S ∩ T, ε := by
      rw [← Finset.sum_filter]
      have h : Finset.univ.filter (fun i => i ∈ S ∩ T) = S ∩ T := by ext i; simp
      rw [h]
    _ = _ := by simp [mul_comm]

theorem exchange (ε : ℝ) (S T : Finset Index) : saving ε S T = saving ε T S := by
  rw [measured,measured,Finset.inter_comm]

theorem addDisjoint (ε : ℝ) (S T Us : Finset Index) (h : Disjoint S T) :
    saving ε (S ∪ T) Us = saving ε S Us + saving ε T Us ∧
    saving ε Us (S ∪ T) = saving ε Us S + saving ε Us T := by
  have eq : saving ε (S ∪ T) Us = saving ε S Us + saving ε T Us := by
    have dis := h.mono (Finset.inter_subset_left (s₁ := S) (s₂ := Us))
      (Finset.inter_subset_left (s₁ := T) (s₂ := Us))
    simp only [measured,Finset.union_inter_distrib_right,Finset.card_union_of_disjoint dis,
      Nat.cast_add,mul_add]
  exact ⟨eq,by rw [exchange ε Us (S ∪ T),exchange ε Us S,exchange ε Us T]; exact eq⟩

private theorem readCovered (w : LocalWord)
    (run : ∃ z, Executes step w (occTwo site) z ∧ z.1 = (occTwo site).1)
    (cover : charge w ⊆ Finset.univ.image key) :
    (∀ i : Index, Fixed097.fits (w.append (PredictorBoundary310.trial i.castSucc)) ↔
      key i ∉ charge w) ∧
    (∀ ε : ℝ, readPrice ε w = price ε w) := by
  classical
  obtain ⟨z,hz,grid⟩ := run
  have cap : (charge w).card ≤ 3 := (Finset.card_le_card cover).trans (by
    rw [Finset.card_image_of_injective _ key_injective]; decide)
  have paid := (Fixed097.fits_iff w).mpr ⟨⟨z,hz⟩,cap⟩
  have lit : z.1.1 pairAddress = true := by
    rw [grid]; change decide (pairAddress = pairAddress) = true; simp
  have field : (z.1.2 site site).1.y = 1 := by rw [grid]; decide
  obtain ⟨k,_,single,rows,inside,_,counts⟩ := Fixed097.arbitrary_history
    Fixed097.native_calibrated w paid (Fixed097.raw_trials_of_endpoint hz lit field)
  have named (i : Index) : k i.castSucc = key i := by
    apply Finset.singleton_inj.mp
    rw [← single]
    fin_cases i
    · exact SaturatedHistories.probe_charge .pair
    · exact SaturatedHistories.probe_charge .first
    · exact SaturatedHistories.probe_charge .second
  have sub : charge w ⊆ Finset.univ.image k := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (cover hr)
    rw [← named]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨fun i => (rows i.castSucc).trans ?_,fun ε =>
    congrArg (fun n : ℕ => ε * (n : ℝ)) (counts (inside.mpr sub)).2⟩
  rw [named,and_iff_right sub]

private theorem requestRun (S : Finset Index) :
    ∃ z, Executes step (request S) (occTwo site) z ∧ z.1 = (occTwo site).1 := by
  apply advance
  change decide (pairAddress = pairAddress) = true
  simp

private theorem requestCover (S : Finset Index) : charge (request S) ⊆ Finset.univ.image key := by
  rw [charged]
  exact Finset.image_subset_image (Finset.subset_univ _)

theorem readRequest (ε : ℝ) (S : Finset Index) : readPrice ε (request S) = price ε (request S) :=
  (readCovered _ (requestRun S) (requestCover S)).2 ε

theorem readSerial (ε : ℝ) (S T : Finset Index) :
    readPrice ε (serial S T) = price ε (serial S T) := by
  apply (readCovered _ (paidSerial S T).1 ?_).2
  rw [(paidSerial S T).2.2]
  exact Finset.image_subset_image (Finset.subset_univ _)

theorem fromContinuations (ε : ℝ) (S T : Finset Index) :
    readPrice ε (request S) + readPrice ε (request T) - readPrice ε (serial S T) =
      tableForm (table ε) (indicator S) (indicator T) := by
  rw [readRequest,readRequest,readSerial,scoreFromBills]
  rfl

/-- At the fixed original launch, the continuation equivalence of these
    canonical service words has precisely the eight named requests as classes. -/
theorem distinguishRequests (S T : Finset Index) :
    Seeker.Probes310.paid 1 (occTwo site) (request S) =
      Seeker.Probes310.paid 1 (occTwo site) (request T) ↔ S = T := by
  classical
  have test (Us : Finset Index) (i : Index) :
      Seeker.Probes310.paid 1 (occTwo site) (request Us) (PredictorBoundary310.offer i.castSucc)
        ↔ i ∉ Us := by
    have h := (readCovered _ (requestRun Us) (requestCover Us)).1 i
    rw [charged] at h
    change Fixed097.fits ((request Us).append (PredictorBoundary310.trial i.castSucc)) ↔ i ∉ Us
    simpa only [Finset.mem_image,key_injective.eq_iff,exists_eq_right] using h
  constructor
  · intro eq
    ext i
    have e := Iff.of_eq (congrFun eq (PredictorBoundary310.offer i.castSucc))
    exact not_iff_not.mp ((test S i).symm.trans (e.trans (test T i)))
  · rintro rfl
    rfl

/-- The continuation-derived score transports to any representative of a
    preparation's entire paid future when the terminal word is fixed. -/
theorem samePreparation {u v : LocalWord}
    (same : Seeker.Probes310.paid 1 (occTwo site) u = Seeker.Probes310.paid 1 (occTwo site) v)
    (t : LocalWord) (ε : ℝ) :
    readPrice ε u + readPrice ε t - readPrice ε (u.append t) =
    readPrice ε v + readPrice ε t - readPrice ε (v.append t) := by
  have after : Seeker.Probes310.paid 1 (occTwo site) (u.append t) =
      Seeker.Probes310.paid 1 (occTwo site) (v.append t) := by
    funext ⟨k,f⟩
    simpa only [Seeker.Probes310.paid,APFSib.OriginalResidual.residual,Word.append_assoc]
      using congrFun same ⟨k,t.append f⟩
  have priceEq {a b : LocalWord}
      (eq : Seeker.Probes310.paid 1 (occTwo site) a = Seeker.Probes310.paid 1 (occTwo site) b) :
      readPrice ε a = readPrice ε b := by
    have rows : Fixed097.failedAt Fixed097.native a = Fixed097.failedAt Fixed097.native b := by
      ext i
      simp only [Fixed097.failedAt,Finset.mem_filter,Finset.mem_univ,true_and]
      change (¬ Seeker.Probes310.paid 1 (occTwo site) a (PredictorBoundary310.offer i)) ↔
             (¬ Seeker.Probes310.paid 1 (occTwo site) b (PredictorBoundary310.offer i))
      rw [eq]
    exact congrArg (fun A : Finset Fixed097.Label => ε * (A.card : ℝ)) rows
  rw [priceEq same,priceEq after]

end Astra.JointRequestK1
