import WriterBoundary

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)

namespace APFOne.FullLinkedService

/-- At a supplied state, the unchanged server fulfills its entire carried family
    at its own three addresses exactly when its original first fragment is enabled. -/
theorem service_iff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (x : St gTwo) :
    WriterBoundary.ServesAt C hr x (act (writer site) x) ↔
      gainPair false (x.1.2 site site) ≠ zeroJ := by
  constructor
  · intro service
    exact ((WriterBoundary.writer_rule site x _).mp service.2.1).1
  · intro gain
    let cut := act (writer site) x
    have write : step gTwo gTwo (writer site) x cut := ⟨gain,rfl⟩
    have paid : cut.1.1 (pairKey site) = true := by
      change Function.update x.1.1 (pairKey site) true (pairKey site) = true
      exact Function.update_self ..
    have keep := (ServingMotion.executes_iff site cut (ServingMotion.finish cut)).2 ⟨paid,rfl⟩
    have word : Executes step (FirstPairRecord.fullProtocol site).val.2 x (ServingMotion.finish cut) :=
      ⟨cut,write,keep⟩
    have bill : resource gTwo (FirstPairRecord.fullProtocol site).val =
        resource gTwo (pKeepTwo site).val := bill_at_every_phase 0 site
    obtain ⟨supp,joint⟩ := FirstPairRecord.complete_joint C hr site
    exact ⟨rfl,write,word,⟨⟨_,word⟩,bill ▸ (ServingMotion.admitted_from_start C hc site Finset.univ).2⟩,
      joint,FamilyRepair.established C hr site cut paid,supp,bill,bill ▸ ServingMotion.exact_bill site⟩

/-- The keeper retains the full filtered grid field. With a common book
    and marks its finish agrees exactly iff the two local projections agree. -/
theorem same_finish_iff (x y : St gTwo) (book : x.1.1 = y.1.1) (marks : x.2 = y.2) :
    ServingMotion.finish (act (writer site) x) = ServingMotion.finish (act (writer site) y) ↔
      gainPair false (x.1.2 site site) = gainPair false (y.1.2 site site) := by
  constructor
  · intro h
    have atSite := congrArg (fun s : St gTwo => s.1.2 site site) h
    change onlyAtJ site site (gainPair false (x.1.2 site site)) site site =
      onlyAtJ site site (gainPair false (y.1.2 site site)) site site at atSite
    simpa only [onlyAtJ, true_and, if_true] using atSite
  · intro h
    apply congrArg ServingMotion.finish
    refine Prod.ext (Prod.ext ?_ ?_) marks
    · exact congrArg (fun bk => Function.update bk (pairKey site) true) book
    · exact congrArg (onlyAtJ site site) h

/-- The required four amplitudes, rather than a remote field split, determine
    literal equality with the previous named raw finish. -/
theorem named_finish_iff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (F : JField) (r a : Bool) :
    ServingMotion.finish (act (writer site) (ScaledService.fromField F (LoadedResult.ctrl a).2)) =
      ServingMotion.finish (RouteService.cut r a) ↔
    gainPair false (F site site) = CornerScalar.joint (LoadedResult.scale r) TwoWays.singlet := by
  have old := (RouteService.full_service C hc hr GeometricService.source
    GeometricService.reaches_original_joints r a).2.1
  rw [old.2]
  have same := same_finish_iff (ScaledService.fromField F (LoadedResult.ctrl a).2)
    (WriterBoundary.arrival r a) rfl rfl
  rw [WriterBoundary.routed_gain] at same
  exact same

/-- If the unchanged full process serves on both prepared fields, all the
    original registered distinctions agree at the first cut for equal input
    books and reported marks. No particular flight, retained joint or phase is assumed. -/
theorem first_registered_equal (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x y : St gTwo} (book : x.1.1 = y.1.1) (marks : RelativeRead.reported x = RelativeRead.reported y)
    (fresh : x.1.1 (pairKey site) = false)
    (left : gainPair false (x.1.2 site site) ≠ zeroJ)
    (right : gainPair false (y.1.2 site site) ≠ zeroJ) :
    WriterBoundary.ServesAt C hr x (act (writer site) x) ∧
    WriterBoundary.ServesAt C hr y (act (writer site) y) ∧
    (act (writer site) x).1.1 = (act (writer site) y).1.1 ∧
    (∀ d : Dist gTwo, d.val (act (writer site) x) = d.val (act (writer site) y)) := by
  have sx := (service_iff C hc hr x).2 left
  have sy := (service_iff C hc hr y).2 right
  obtain ⟨_,_,_,books,_,dist⟩ := LoadedRecordBill.same_first_registered site book marks fresh sx.2.1 sy.2.1
  exact ⟨sx,sy,books,dist⟩

end APFOne.FullLinkedService

#print axioms APFOne.FullLinkedService.service_iff
#print axioms APFOne.FullLinkedService.same_finish_iff
#print axioms APFOne.FullLinkedService.named_finish_iff
#print axioms APFOne.FullLinkedService.first_registered_equal
