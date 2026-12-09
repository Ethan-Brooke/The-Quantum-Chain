import HistoryClasses
import PortExchange
import ReferenceEmitter

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)

namespace APFOne.JointObservation

abbrev LocalClass (C : NNReal) := APFB01.PhysicalState (InClass C gTwo)

def input (route setting donorSetting : Bool) : PortExchange.PairState :=
  (GridFollower.terminal route setting,ReferenceEmitter.endState donorSetting)

def isolated (C : NNReal) (x : PortExchange.PairState) : LocalClass C × LocalClass C :=
  (APFB01.physicalClass (InClass C gTwo) x.1,APFB01.physicalClass (InClass C gTwo) x.2)

def receiverClass (C : NNReal) (x : PortExchange.PairState) : LocalClass C :=
  APFB01.physicalClass (InClass C gTwo) (PortExchange.swap x).1

def detects (C : NNReal) (x : PortExchange.PairState) : Prop :=
  InClass C gTwo (PortExchange.swap x).1 ⟨gTwo,SpatialReceiver.word⟩

/-- The donor is the *same raw endpoint* in both trials; the signal marks are
fixed and only its route differs. -/
theorem same_isolated (C : NNReal) (a b : Bool) :
    (input false a b).2 = (input true a b).2 ∧
    isolated C (input false a b) = isolated C (input true a b) :=
  ⟨rfl,Prod.ext ((HistoryClasses.finish_classes C false a true a).mpr rfl) rfl⟩

theorem loaded (r a b : Bool) : (PortExchange.swap (input r a b)).1 = SpatialReceiver.loaded r a := by
  have supplied : (ReferenceEmitter.endState b).1.2 SpatialReceiver.port site = SpatialReceiver.reference := by
    rw [ReferenceEmitter.output_field]
    rfl
  exact (PortExchange.transferred r a (ReferenceEmitter.endState b) supplied).1

theorem actual_decision (C : NNReal) (r a b : Bool) : detects C (input r a b) ↔ r = true := by
  unfold detects
  rw [loaded]
  exact SpatialReceiver.loaded_admitted C r a

/-- Equal isolated classes give opposite outcomes under the one fixed local
continuation on the receiver *after* the same raw coupling. -/
theorem different_receiver_classes (C : NNReal) (a b : Bool) :
    receiverClass C (input false a b) ≠ receiverClass C (input true a b) := by
  intro eq
  let allowed : LocalClass C → Prop := Quot.lift
    (fun z => InClass C gTwo z ⟨gTwo,SpatialReceiver.word⟩) (fun _ _ h => congrFun h _)
  have both : detects C (input false a b) = detects C (input true a b) := congrArg allowed eq
  exact Bool.false_ne_true ((actual_decision C false a b).mp (both.mpr ((actual_decision C true a b).mpr rfl)))

/-- No function on the product of isolated B01 classes can give the joined
receiver class, even just on these two executable signal routes and one donor. -/
theorem no_class_factor (C : NNReal) (a b : Bool) :
    ¬ ∃ f : LocalClass C × LocalClass C → LocalClass C,
      ∀ r : Bool, f (isolated C (input r a b)) = receiverClass C (input r a b) := by
  rintro ⟨f,law⟩
  exact different_receiver_classes C a b ((law false).symm.trans
    ((congrArg f (same_isolated C a b).2).trans (law true)))

/-- The smaller output consisting only of the detector's admission likewise
cannot descend. This excludes every Boolean test on the two isolated classes. -/
theorem no_decision_factor (C : NNReal) (a b : Bool) :
    ¬ ∃ accepts : LocalClass C × LocalClass C → Prop,
      ∀ r : Bool, accepts (isolated C (input r a b)) ↔ detects C (input r a b) := by
  rintro ⟨accepts,law⟩
  have accepted := (law true).mpr ((actual_decision C true a b).mpr rfl)
  rw [← (same_isolated C a b).2] at accepted
  exact Bool.false_ne_true ((actual_decision C false a b).mp ((law false).mp accepted))

theorem no_boolean_factor (C : NNReal) (a b : Bool) :
    ¬ ∃ f : LocalClass C × LocalClass C → Bool,
      ∀ r : Bool, f (isolated C (input r a b)) = true ↔ detects C (input r a b) := by
  rintro ⟨f,law⟩
  exact no_decision_factor C a b ⟨fun p => f p = true,law⟩

/-- Feasibility and budget of the two original preparations are accounted for
separately from the all-capacity statement about their physical classes. -/
theorem original_inputs (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (r a b : Bool) :
    let source := RouteService.start GeometricService.source
    Executes step (PortService.history a a r) source (input r a b).1 ∧
    InClass C gTwo source ⟨gTwo,PortService.history a a r⟩ ∧
    Executes step (ReferenceEmitter.network b) source (input r a b).2 ∧
    (InClass C gTwo source ⟨gTwo,ReferenceEmitter.network b⟩ ↔ 3 ≤ C) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ran,_⟩ := PortService.full_service C hc hr a r
  obtain ⟨_,_,donor,_,room⟩ := ReferenceEmitter.attached C hc hr b
  exact ⟨ran,(PortService.admitted_iff C hc hr a a r).mpr rfl,donor,room⟩

#print axioms same_isolated
#print axioms different_receiver_classes
#print axioms no_class_factor
#print axioms no_decision_factor
#print axioms no_boolean_factor
#print axioms original_inputs
end APFOne.JointObservation
