import OccupiedRhythm
import ReturnedSinglet
import ScaleProfile

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.RemoteRepair APFOne.ReturnedSinglet APFOne.OccupiedRhythm

open APFOne.OccupiedFlight APFOne.KnockProfile

namespace APFOne.JointRestoration

/-- Original grid lap, repeated once in the response. The final writer restores
the localized carrier at its original site. Neither word acts on the rings. -/
def repair := lapWord.append (Word.single (writer home))
def experiment := lapWord.append (repair.append (pKeepTwo home).val.2)

def withField (x : St gTwo) (f : JField) : St gTwo := ((x.1.1,f),x.2)
def disrupted (x : St gTwo) := withField x (lap seed)
def restored (x : St gTwo) := ScaleProfile.state (-16) x

private theorem lap_exec (x : St gTwo) (f : JField) :
    Executes step lapWord (withField x f) (withField x (lap f)) := by
  exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
    _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem disturbance_price : charge lapWord = ∅ := by
  simp [lapWord,charge,keptByFragments,keptFrag,TiedGrid.kf]

private theorem project_returned :
    madePairF home false result = ScaleProfile.field (-16) seed := by
  change onlyAtJ home home (gainPair false (result home home)) = _
  rw [values.1]
  exact ScaleProfile.localized (-16) home home (gainPair false TwoWays.singlet)

private theorem actual_steps (x : St gTwo) (fieldAt : x.1.2 = seed)
    (paid : x.1.1 (pairKey home) = true) :
    Executes step lapWord x (disrupted x) ∧
    Executes step repair (disrupted x) (restored x) := by
  have initial : withField x seed = x := by rw [← fieldAt]; rfl
  refine ⟨initial ▸ lap_exec x seed,?_⟩
  have ready : runs (writer home) (withField x result) := by
    change pairOpen false (result home home)
    rw [values.1]
    simp [pairOpen,gainPair,homeJoint,zeroJ]
  have hit : act (writer home) (withField x result) = restored x := by
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · change Function.update x.1.1 (pairKey home) true = x.1.1
      funext r
      by_cases eq : r = pairKey home
      · subst r; simpa using paid.symm
      · simp [Function.update_of_ne eq]
    · change madePairF home false result = ScaleProfile.field (-16) x.1.2
      rw [fieldAt,project_returned]
  exact (executes_append step _ _ _ _).2 ⟨withField x result,lap_exec x (lap seed),
    _,⟨ready,hit.symm⟩,rfl⟩

/-- The home probe becomes physically unavailable even though the recorded side
and the original three-task service remain in place. The repair brings back the
entire original continuation profile. -/
theorem loss_and_return (C : NNReal) (hc : 1 ≤ C) (x : St gTwo) (fieldAt : x.1.2 = seed)
    (paid : x.1.1 (pairKey home) = true) :
    InClass C gTwo x (probe home) ∧
    ¬ InClass C gTwo (disrupted x) (probe home) ∧
    (disrupted x).1.1 (pairKey home) = true ∧
    InClass C gTwo (disrupted x) (pKeepTwo home).val ∧
    InClass C gTwo (restored x) (probe home) ∧
    APFB01.physicalClass (InClass C gTwo) (restored x) = APFB01.physicalClass (InClass C gTwo) x := by
  have live : InClass C gTwo x (probe home) := by
    apply (probe_iff C hc home x).mpr
    rw [fieldAt]
    change pairOpen false (onlyAtJ home home (gainPair false TwoWays.singlet) home home)
    simp only [onlyAtJ,true_and,if_true]
    exact ByTheTie.at_the_tie_only_the_side_opposed_can_be_gained_and_each_way_can_gain_either_side.2.1
  have lost : ¬ InClass C gTwo (disrupted x) (probe home) := by
    intro can
    have h := (probe_iff C hc home _).mp can
    change pairOpen false (lap seed home home) at h
    have vanishes : lap seed home home = zeroJ := rfl
    exact h (by rw [vanishes]; rfl)
  have available := (every_phase_serves_original C hc home (disrupted x) paid 0).1
  exact ⟨live,lost,paid,available,(iff_of_eq (congrFun (ScaleProfile.profile C (-16) (by decide) x) (probe home))).mpr live,
    ScaleProfile.physical C (-16) (by decide) x⟩

private theorem full_bill : resource gTwo ⟨gTwo,experiment⟩ = resource gTwo (pKeepTwo home).val := by
  let serve : Word Fr gTwo gTwo := (pKeepTwo home).val.2
  change charge (lapWord.append ((lapWord.append (Word.single (writer home))).append serve)) = charge serve
  rw [charge_append,charge_append (lapWord.append _) serve,charge_append lapWord,
    disturbance_price,Finset.empty_union,Finset.empty_union]
  exact (charge_append (Word.single (writer home)) serve).symm.trans (bill_at_every_phase 0 home)

theorem original_response (C : NNReal) (hc : 1 ≤ C) (x : St gTwo) (fieldAt : x.1.2 = seed)
    (paid : x.1.1 (pairKey home) = true) :
    Executes step lapWord x (disrupted x) ∧ Executes step repair (disrupted x) (restored x) ∧
    Executes step (pKeepTwo home).val.2 (restored x) (ServingMotion.finish (restored x)) ∧
    InClass C gTwo x ⟨gTwo,experiment⟩ ∧
    resource gTwo ⟨gTwo,experiment⟩ = resource gTwo (pKeepTwo home).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,experiment⟩) = 3 := by
  obtain ⟨out,back⟩ := actual_steps x fieldAt paid
  have serve := (ServingMotion.executes_iff home (restored x) _).mpr ⟨paid,rfl⟩
  have all := (executes_append step _ _ _ _).2 ⟨_,out,(executes_append step _ _ _ _).2 ⟨_,back,serve⟩⟩
  refine ⟨out,back,serve,⟨⟨_,all⟩,?_⟩,full_bill,full_bill ▸ ServingMotion.exact_bill home⟩
  rw [full_bill]
  exact (ServingMotion.admitted_from_start C hc home Finset.univ).2

#print axioms loss_and_return
#print axioms original_response
end APFOne.JointRestoration
