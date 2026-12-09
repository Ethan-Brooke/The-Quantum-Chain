import AncestryTests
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

open APFPaper5.K1.SideAndRing (held)

theorem classIff (C : NNReal) (u v : St gTwo) :
    APFB01.physicalClass (InClass C gTwo) u = APFB01.physicalClass (InClass C gTwo) v ↔
    InClass C gTwo u = InClass C gTwo v := by
  constructor
  · exact fun h => congrArg (Quot.lift (InClass C gTwo) (fun _ _ k => k)) h
  · exact fun h => Quot.sound h

theorem fourClasses (C : NNReal) (m : Memory) (i j k l : Bool) :
    APFB01.physicalClass (InClass C gTwo) (start m i j) =
      APFB01.physicalClass (InClass C gTwo) (start m k l) ↔ i = k ∧ j = l :=
  (classIff C _ _).trans (twoProfiles C m i j k l)

theorem twoClasses (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (x y u v : D) :
    APFB01.physicalClass (InClass C gTwo) (initial m x y) =
      APFB01.physicalClass (InClass C gTwo) (initial m u v) ↔
      (evenPair x y ↔ evenPair u v) :=
  (classIff C _ _).trans (oldOnlyAgreement C hc hr m x y u v)

def test (C : NNReal) (z : St gTwo) (row : Bool) :=
  InClass C gTwo z ⟨gTwo,ask row row⟩

theorem look (C : NNReal) (m : Memory) (i j : Bool) :
    (test C (start m i j) true ↔ i = true) ∧
    (test C (start m i j) false ↔ j = true) := by
  unfold test
  rw [possible,possible]
  simp

theorem sides (C : NNReal) (m : Memory) (z w : RingState) (hz : held z) (hw : held w) :
    let s := start m (pole (readD z)) (pole (readD w))
    (test C s true ↔ z.1 = true) ∧ (test C s false ↔ w.1 = true) := by
  rw [Contact.sideBit z hz,Contact.sideBit w hw]
  exact look C m _ _

-- A product has zero real part of the complex determinant.
def realDet (j : TwoWays.Joint2) : ℤ :=
  j.1.r * j.2.y - j.1.x * j.2.z - (j.1.y * j.2.r - j.1.z * j.2.x)

theorem productZero (s t : Num4) : realDet (TwoWays.pairOf s t) = 0 := by
  simp only [realDet,TwoWays.pairOf,TwoWays.cmul]
  ring

theorem exactProduct (i j : Bool) : (∃ s t, ports i j = TwoWays.pairOf s t) ↔ i ≠ j := by
  constructor
  · rintro ⟨s,t,e⟩ eq
    subst j
    have z := productZero s t
    rw [← e] at z
    cases i <;> revert z <;> decide
  · intro diff
    cases i <;> cases j
    · exact (diff rfl).elim
    · exact ⟨⟨-2,0,0,-2⟩,⟨0,0,1,0⟩,rfl⟩
    · exact ⟨⟨0,-2,2,0⟩,⟨1,0,0,0⟩,rfl⟩
    · exact (diff rfl).elim

-- No fixed, successful word can manufacture this family from identical grids.
theorem noMarkOnlyOrigin {g : Ctx} (w : Word Fr g gTwo) (input : Bool → Bool → St g)
    (m : Memory) (same : ∀ i j, (input i j).1 = (input false false).1) :
    ¬ ∀ i j, Executes step w (input i j) (start m i j) := by
  intro h
  have e := ResponseDependence.same_grid_after_response w (same true false) (h true false) (h false false)
  have v := congrArg (fun t : TiedGrid.St => (t.2 home home).1.x) e
  change (-2 : ℤ) = 0 at v
  omega

end Seeker.Ancestry
