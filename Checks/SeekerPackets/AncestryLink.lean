import AncestryDelivery
import AncestryClasses
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet (Amp emit landed transport analysed_by_flight)
open Seeker.RingTest Seeker.Core Seeker.Settled
open Seeker.Contact (pole Memory send sideIff)
open APFPaper6.TwoWaysGrid (pairF tickFirst tickSecond
  the_rule_for_the_first_way_carries_a_pair_as_a_pair
  the_rule_for_the_second_way_carries_a_pair_as_a_pair)
open Seeker.Origin
namespace Seeker.Ancestry


def onSource (s : St gTwo) := ∃ (m : Memory) (i j : Bool), s = start m i j
def exemplar (i : Bool) : D := if i then a else b

theorem represents (i : Bool) : pole (exemplar i) = i := by cases i <;> rfl

theorem fromInputs (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (x y : D) :
    InClass C gTwo (supplied m x y) protocol.val ↔
    (test C (supplied m x y) true ↔ test C (supplied m x y) false) := by
  rw [accepted C hc hr,← sideIff]
  unfold supplied
  rw [(look C m _ _).1,(look C m _ _).2]
  cases pole x <;> cases pole y <;> decide

theorem physicalDecision (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (s : St gTwo) (hs : onSource s) :
    InClass C gTwo s protocol.val ↔ (test C s true ↔ test C s false) := by
  obtain ⟨m,i,j,rfl⟩ := hs
  have k := fromInputs C hc hr m (exemplar i) (exemplar j)
  unfold supplied at k
  rw [represents,represents] at k
  exact k

theorem ringDecision (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (x y : D) :
    InClass C gTwo (supplied m x y) protocol.val ↔ readRun (familyOf x y) := by
  rw [accepted C hc hr,exactPhase,familyPhase]

theorem fixedMarks {g h : Ctx} (w : Word Fr g h) {s t : St g} {u v : St h}
    (eq : s.2 = t.2) (l : Executes step w s u) (r : Executes step w t v) : u.2 = v.2 := by
  have k := ResponseDependence.combine_runs w l r
  have c : ResponseDependence.combine s t = s := Prod.ext rfl eq.symm
  rw [c] at k
  have e := endpoint w l k
  have e2 := congrArg Prod.snd e
  exact e2

theorem headingsLost (m : Memory) :
    supplied m a a = supplied m (rev a) a ∧ a ≠ rev a := by
  exact ⟨rfl,by decide⟩

theorem noRawDecoder (m : Memory) :
    ¬ ∃ d : St gTwo → D, ∀ x y : D, d (supplied m x y) = x := by
  rintro ⟨d,h⟩
  obtain ⟨e,ne⟩ := headingsLost m
  exact ne ((h a a).symm.trans ((congrArg d e).trans (h (rev a) a)))

end Seeker.Ancestry
