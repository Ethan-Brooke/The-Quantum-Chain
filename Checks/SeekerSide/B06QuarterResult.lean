import FromArchive
import ParityCarrier

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3
open APFPaper1.RecordOccupant APFB06.ByTheTie APFOne.ByTheTie APFOne.TurnWriter

namespace APFOne.RemoteRepair

/-- One co-selected nonzero carrier satisfies the proposed actual-use B06 and
has the exact opposed relation of pass 224. Its whole serving word runs at its
own representative; the original paid writer also runs from the missing mate.
No original history from any preparation missing that record reaches the carrier. -/
theorem two_site_B06_writer_boundary (C : NNReal) (hC : 1 ≤ C) (p q : V3)
    (different : parity p ≠ parity q) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC
    let a := Retarget.alignment C hr p (field p q)
    let x := target p q
    Retarget.Proposed C hr {⟨gTwo,a⟩} ∧
    APFB01.physicalClass (InClass C gTwo) x = a.carrier ∧
    WhollyJointByTheTie sideOfWay (foundInTurn (x.1.2 p p)) theTie Finset.univ (differ sideOfWay 0 1) ∧
    (∀ readings : Two, readings ∈ allowed (foundInTurn (x.1.2 p p)) theTie ↔ readings 1 = !readings 0) ∧
    pKeepTwo p ∈ Retarget.joints C hr gTwo a.carried ∧
    InClass C gTwo x (pKeepTwo p).val ∧
    Executes step (pKeepTwo p).val.2 x (ServingMotion.finish x) ∧
    InClass C gTwo (mate p x) ⟨gTwo,writeServe p⟩ ∧
    resource gTwo ⟨gTwo,writeServe p⟩ = resource gTwo (pKeepTwo p).val ∧
    calibration gTwo (resource gTwo (pKeepTwo p).val) = 3 ∧
    (∀ {g : Ctx} (w : Word Fr g gTwo) (z : St g) (y : St gTwo),
      z.1.1 (pairKey p) = false → Executes step w z y →
        APFB01.physicalClass (InClass C gTwo) y ≠ a.carrier) := by
  dsimp only
  obtain ⟨typed,joint,admitted,serves,price⟩ := Retarget.field_transfer_from_pass223 C hC p (field p q)
  have distinct : q ≠ p := fun eq => different (congrArg parity eq.symm)
  obtain ⟨written,records,_,_⟩ := paid_repair_loses_remote C hC p q distinct 0
  refine ⟨typed,rfl,(local_relation p q).2,(local_relation p q).1,joint,admitted,serves,
    written,records,price,?_⟩
  intro g w z y absent run equalCarrier
  exact no_missing_history_to_two_site_carrier C hC p q different w z y absent run
    (congrArg (Quot.lift (InClass C gTwo) (fun _ _ same => same)) equalCarrier)

#print axioms two_site_B06_writer_boundary
end APFOne.RemoteRepair
