import FirstPairRecord
import CornerScalar

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside (twoModulators)
open APFOne.TurnWriter APFOne.OccupiedFlight

namespace APFOne.ScaledService

/-- The source may occupy any set of cells; the grid record book starts blank. -/
def fromField (F : JField) (marks : APFMark.Words.St twoModulators) : St gTwo :=
  ((fun _ => false,F),marks)

theorem nonzero_singlet (k : ℤ × ℤ) (hk : k ≠ (0,0)) :
    CornerScalar.joint k TwoWays.singlet ≠ zeroJ := by
  intro h
  have re := congrArg (fun j : TwoWays.Joint2 => j.1.y) h
  have im := congrArg (fun j : TwoWays.Joint2 => j.1.z) h
  apply hk
  apply Prod.ext
  · simpa [CornerScalar.joint,CornerScalar.num,TwoWays.cmul,TwoWays.singlet,zeroJ] using re
  · simpa [CornerScalar.joint,CornerScalar.num,TwoWays.cmul,TwoWays.singlet,zeroJ] using im

theorem writes_from_field (p : V3) (F : JField) (k : ℤ × ℤ) (hk : k ≠ (0,0))
    (kept : gainPair false (F p p) = CornerScalar.joint k TwoWays.singlet)
    (marks : APFMark.Words.St twoModulators) :
    step gTwo gTwo (writer p) (fromField F marks)
      (CornerScalar.state k (FirstPairRecord.target p marks)) := by
  constructor
  · change gainPair false (F p p) ≠ zeroJ
    rw [kept]
    exact nonzero_singlet k hk
  · symm
    refine Prod.ext ?_ rfl
    apply Prod.ext
    · change Function.update (fun _ => false) (pairKey p) true = fun r => decide (r = pairKey p)
      funext r
      by_cases h : r = pairKey p
      · subst r; simp
      · simp [h]
    · change onlyAtJ p p (gainPair false (F p p)) = CornerScalar.field k (onlyAtJ p p TwoWays.singlet)
      rw [kept,CornerScalar.localized]

/-- Common nonzero Gaussian gain preserves the original B01 physical classes
both at the cut and the named finish. The raw output is the scaled target. -/
theorem service_from_scaled_filter (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (p : V3) (F : JField) (k : ℤ × ℤ) (hk : k ≠ (0,0))
    (kept : gainPair false (F p p) = CornerScalar.joint k TwoWays.singlet)
    (marks : APFMark.Words.St twoModulators) :
    let a := fromField F marks
    let target := FirstPairRecord.target p marks
    let cut := CornerScalar.state k target
    let y := ServingMotion.finish cut
    let w := FirstPairRecord.fullProtocol p
    (∀ r, a.1.1 r = false) ∧ w.val.2 = Word.cons (writer p) (pKeepTwo p).val.2 ∧
    step gTwo gTwo (writer p) a cut ∧ cut.1.1 (pairKey p) = true ∧ cut.2 = marks ∧
    APFB01.physicalClass (InClass C gTwo) cut = APFB01.physicalClass (InClass C gTwo) target ∧
    APFB01.physicalClass (InClass C gTwo) y =
      APFB01.physicalClass (InClass C gTwo) (ServingMotion.finish target) ∧
    w ∈ Retarget.joints C hr gTwo (alignTwo C hr p).carried ∧
    Executes step w.val.2 a y ∧ InClass C gTwo a w.val ∧
    (∀ t ∈ (alignTwo C hr p).carried, t.val (APFB01.physicalClass (InClass C gTwo) y) = true) ∧
    (∀ D : Dist gTwo, supportOf gTwo w D = supportOf gTwo (pKeepTwo p) D) ∧
    resource gTwo w.val = resource gTwo (pKeepTwo p).val ∧ calibration gTwo (resource gTwo w.val) = 3 := by
  dsimp only
  let target := FirstPairRecord.target p marks
  let cut := CornerScalar.state k target
  have paid : cut.1.1 (pairKey p) = true := decide_eq_true rfl
  have first := writes_from_field p F k hk kept marks
  have last := (ServingMotion.executes_iff p cut _).mpr ⟨paid,rfl⟩
  have full : Executes step (writeServe p) (fromField F marks) (ServingMotion.finish cut) :=
    ⟨_,first,last⟩
  have bill := bill_at_every_phase 0 p
  have initialPhysical := CornerScalar.physical C k hk target
  have finalPhysical := CornerScalar.physical C k hk (ServingMotion.finish target)
  obtain ⟨support,member⟩ := FirstPairRecord.complete_joint C hr p
  exact ⟨fun _ => rfl,rfl,first,paid,rfl,initialPhysical,finalPhysical,member,full,
    ⟨⟨_,full⟩,bill ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2⟩,
    FamilyRepair.established C hr p cut paid,support,bill,bill ▸ ServingMotion.exact_bill p⟩

/-- Raw equality with the literal unscaled target is stricter than B01 equality. -/
theorem exact_raw_target_iff (k : ℤ × ℤ) (p : V3) (marks : APFMark.Words.St twoModulators) :
    CornerScalar.state k (FirstPairRecord.target p marks) = FirstPairRecord.target p marks ↔ k = (1,0) := by
  constructor
  · intro eq
    have fieldAt := congrArg (fun z : St gTwo => z.1.2 p p) eq
    change CornerScalar.joint k (onlyAtJ p p TwoWays.singlet p p) = onlyAtJ p p TwoWays.singlet p p at fieldAt
    simp only [onlyAtJ,true_and,if_true] at fieldAt
    have re := congrArg (fun j : TwoWays.Joint2 => j.1.y) fieldAt
    have im := congrArg (fun j : TwoWays.Joint2 => j.1.z) fieldAt
    apply Prod.ext
    · simpa [CornerScalar.joint,CornerScalar.num,TwoWays.cmul,TwoWays.singlet] using re
    · simpa [CornerScalar.joint,CornerScalar.num,TwoWays.cmul,TwoWays.singlet] using im
  · rintro rfl
    refine Prod.ext ?_ rfl
    refine Prod.ext rfl ?_
    funext u v
    change CornerScalar.joint (1,0) _ = _
    simp [CornerScalar.joint,CornerScalar.num,TwoWays.cmul]

end APFOne.ScaledService

#print axioms APFOne.ScaledService.writes_from_field
#print axioms APFOne.ScaledService.service_from_scaled_filter
#print axioms APFOne.ScaledService.exact_raw_target_iff
