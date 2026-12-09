import B06QuarterResult
import CommonFlipRepair
import Definitions.Def_APFPaper5_K2_RecordedClass

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.RemoteRepair

namespace APFOne.RecordedArrival

/-- The complete family of declared side readings in the original context. -/
def sides (x : St gTwo) (d : Dist gTwo) : Bool := d.val x

theorem identical_sides (p q : V3) : sides (occTwo p) = sides (target p q) := by
  funext d
  rcases d with ⟨_, ⟨k, rfl⟩ | ⟨i, rfl⟩⟩
  · cases k <;> rfl
  · rfl

/-- The same result for every finite list in K2 and every record it keeps.
The quantified function can in particular be the family's actual kept-record list. -/
theorem identical_recorded_class {R : Type*} (p q : V3) (L : Finset (Dist gTwo))
    (keeps : Finset (Dist gTwo) → R → Bool) :
    APFPaper5.K2.heldFamily (fun d : Dist gTwo => d.val) L (occTwo p) =
        APFPaper5.K2.heldFamily (fun d : Dist gTwo => d.val) L (target p q) ∧
    APFPaper5.K2.recordedClass keeps (fun d : Dist gTwo => d.val) L (occTwo p) =
        APFPaper5.K2.recordedClass keeps (fun d : Dist gTwo => d.val) L (target p q) := by
  have h : APFPaper5.K2.heldFamily (fun d : Dist gTwo => d.val) L (occTwo p) =
      APFPaper5.K2.heldFamily (fun d : Dist gTwo => d.val) L (target p q) := by
    ext d
    simp only [APFPaper5.K2.heldFamily, Finset.mem_filter]
    rw [show d.val (occTwo p) = d.val (target p q) from congrFun (identical_sides p q) d]
  exact ⟨h,congrArg (APFPaper5.K2.keptClass keeps) h⟩

theorem same_full_b06_task (C : NNReal) (hr : Respects C) (p q : V3) :
    (alignTwo C hr p).carried = (Retarget.alignment C hr p (field p q)).carried := rfl

/-- An executed prefix starts with the designated record missing and lands in the
exact physical class. From that cut the original full B06 serving word runs. The
concatenation fits the original budget and retains the very same record set and bill. -/
def paidArrival (C : NNReal) (p : V3) (t : St gTwo) : Prop :=
  ∃ (w : Word Fr gTwo gTwo) (z y : St gTwo),
    z.1.1 (pairKey p) = false ∧ Executes step w z y ∧
    APFB01.physicalClass (InClass C gTwo) y = APFB01.physicalClass (InClass C gTwo) t ∧
    Executes step (pKeepTwo p).val.2 y (ServingMotion.finish y) ∧
    InClass C gTwo z ⟨gTwo,Word.append w (pKeepTwo p).val.2⟩ ∧
    resource gTwo ⟨gTwo,Word.append w (pKeepTwo p).val.2⟩ = resource gTwo (pKeepTwo p).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,Word.append w (pKeepTwo p).val.2⟩) = 3

theorem named_arrives (C : NNReal) (hC : 1 ≤ C) (p : V3) : paidArrival C p (occTwo p) := by
  obtain ⟨written,service,admitted,bill,price⟩ := named_repair_by_member_reversal p C hC
  exact ⟨Word.single (writer p),mate p (occTwo p),occTwo p,Function.update_self ..,
    written,rfl,service,admitted,bill,price⟩

theorem two_site_does_not_arrive (C : NNReal) (hC : 1 ≤ C) (p q : V3)
    (different : parity p ≠ parity q) : ¬ paidArrival C p (target p q) := by
  rintro ⟨w,z,y,absent,run,same,_⟩
  exact no_missing_history_to_two_site_carrier C hC p q different w z y absent run
    (congrArg (Quot.lift (InClass C gTwo) (fun _ _ eq => eq)) same)

/-- Independently of reachability, an affordable original continuation distinguishes
the two carriers whose complete recorded sides agree. -/
theorem different_physical_carriers (C : NNReal) (hC : 1 ≤ C) (p q : V3) (hpq : q ≠ p) :
    APFB01.physicalClass (InClass C gTwo) (occTwo p) ≠
      APFB01.physicalClass (InClass C gTwo) (target p q) := by
  intro same
  have eq := congrArg (Quot.lift (InClass C gTwo) (fun _ _ h => h)) same
  have seen := target_accepts_probe C hC p q hpq
  change InClass C gTwo (occTwo p) = InClass C gTwo (target p q) at eq
  rw [← eq] at seen
  have openProbe := (probe_iff C hC q _).mp seen
  change openPairAt q false (tiedAt p) at openProbe
  simpa [openPairAt,tiedAt,onlyAtJ,hpq,pairOpen,gainPair,zeroJ] using openProbe

/-- An incoming paid history with the full original B06 service cannot be
decided by any predicate on the total vector of all declared side readings. -/
theorem no_criterion_on_all_recorded_sides (C : NNReal) (hC : 1 ≤ C) (p q : V3)
    (different : parity p ≠ parity q) :
    ¬ ∃ test : (Dist gTwo → Bool) → Prop, ∀ x : St gTwo, test (sides x) ↔ paidArrival C p x := by
  rintro ⟨test,decides⟩
  have named := (decides (occTwo p)).mpr (named_arrives C hC p)
  rw [identical_sides p q] at named
  exact two_site_does_not_arrive C hC p q different ((decides _).mp named)

#print axioms identical_sides
#print axioms identical_recorded_class
#print axioms same_full_b06_task
#print axioms different_physical_carriers
#print axioms named_arrives
#print axioms two_site_does_not_arrive
#print axioms no_criterion_on_all_recorded_sides
end APFOne.RecordedArrival
