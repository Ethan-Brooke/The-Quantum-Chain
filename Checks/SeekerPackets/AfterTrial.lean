import AfterCarry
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
open Seeker.Ancestry
open APFMark.Inside (twoModulators)
namespace Seeker.After


def trial (i j : Bool) : Word Fr gTwo gTwo := .cons (pick i j) run
def finalState (m : Memory) (i j : Bool) :=
  ServingMotion.finish (act (writer site) (bookedGate (book i j) m (ports i j)))

theorem extra (i j : Bool) : Sum.inl (addr i j) ∉ resource gTwo protocol.val := by
  rw [bill,ServingMotion.original_records]
  intro h
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨u,hk,e⟩ := Finset.mem_map.mp h
    have t : u = pairKey site := by simpa using hk
    subst u
    have k : pairKey site ≠ addr i j := by cases i <;> cases j <;> decide
    exact k (Sum.inl.inj e)
  · obtain ⟨_,_,e⟩ := Finset.mem_map.mp h
    cases e

theorem trialKeys (i j : Bool) :
    charge (trial i j) = insert (Sum.inl (addr i j)) (resource gTwo protocol.val) := by
  change charge ((Word.single (pick i j)).append run) = _
  rw [charge_append,preparationBill,Finset.singleton_union]
  rfl

theorem trialPrice (i j : Bool) : calibration gTwo (charge (trial i j)) = 4 := by
  rw [trialKeys]
  have e := ServingMotion.exact_bill site
  rw [← bill] at e
  unfold calibration at *
  rw [Finset.card_insert_of_notMem (extra i j),Nat.cast_add,Nat.cast_one,e]
  norm_num

theorem exactUse (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i j : Bool) :
    delivers (book i j) C hr m (ports i j) ↔ i = j := by
  rw [bookedCriterion _ C hc hr,← fullCriterion C hc hr m,← chosen]
  exact ((taskForcesTurns C hc hr m (0,-2) (-2,0) (2,0) (0,-2)
    (by decide) (by decide)).mpr ⟨rfl,rfl⟩) i j

theorem bookedRun (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    Executes step (trial i i) (common m) (finalState m i i) ∧
    delivers (book i i) C hr m (ports i i) ∧
    (finalState m i i).1.1 (addr i i) = true ∧
    (finalState m i i).1.1 (pairKey site) = true := by
  have h := (exactUse C hc hr m i i).mpr rfl
  refine ⟨⟨_,prepare m i i,h.2.1⟩,h,?_,?_⟩
  · change Function.update (book i i) (pairKey site) true (addr i i) = true
    have e : addr i i ≠ pairKey site := by cases i <;> decide
    rw [Function.update_of_ne e]
    simp [book]
  · change Function.update (book i i) (pairKey site) true (pairKey site) = true
    exact Function.update_self ..

theorem fromProduct (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i j : Bool) :
    InClass C gTwo (common m) ⟨gTwo,trial i j⟩ ↔ i = j ∧ 2 ≤ C := by
  constructor
  · rintro ⟨⟨z,x,s,tail⟩,paid⟩
    have e : x = prepared m i j := s.2.trans (prepare m i j).2.symm
    subst x
    have use : InClass C gTwo (loaded (book i j) m (ports i j)) protocol.val := by
      refine ⟨⟨z,tail⟩,?_⟩
      rw [bill]
      exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
    refine ⟨(exactUse C hc hr m i j).mp ((bookedIff _ C hc hr _ _).mp use),?_⟩
    change calibration gTwo (charge (trial i j)) ≤ C + 2 at paid
    rw [trialPrice] at paid
    have k : (2 : NNReal) + 2 ≤ C + 2 := by norm_num; exact paid
    exact le_of_add_le_add_right k
  · rintro ⟨rfl,h⟩
    refine ⟨⟨_,(bookedRun C hc hr m i).1⟩,?_⟩
    change calibration gTwo (charge (trial i i)) ≤ C + 2
    rw [trialPrice]
    exact le_trans (by norm_num : (4 : NNReal) ≤ 2 + 2) (add_le_add h (le_refl 2))

end Seeker.After
