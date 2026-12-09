import FieldPath
import FieldContinuation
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
open Seeker.After
open APFPaper6.TwoWaysGrid (onlyAtJ)
open Seeker.Return
namespace Seeker.FieldGate


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

open WriterBoundary (addField)
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (lap)
open APFPaper6.TwoWaysGrid (the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order)

def probe (C : NNReal) (s : St gTwo) :=
  InClass C gTwo s ⟨gTwo,writeServe site⟩

theorem probeIff (C : NNReal) (hc : 1 ≤ C) (s : St gTwo) :
    probe C s ↔ runs (writer site) s := by
  constructor
  · rintro ⟨⟨_,_,⟨ok,_⟩,_⟩,_⟩
    exact ok
  · intro ok
    have paid : (act (writer site) s).1.1 (pairKey site) = true := by
      change Function.update s.1.1 (pairKey site) true (pairKey site) = true
      exact Function.update_self ..
    refine ⟨⟨_,_,⟨ok,rfl⟩,(ServingMotion.executes_iff site _ _).mpr ⟨paid,rfl⟩⟩,?_⟩
    change calibration gTwo (charge (writeServe site)) ≤ _
    have p : charge (writeServe site) = resource gTwo (pKeepTwo site).val :=
      bill_at_every_phase 0 site
    rw [p]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

theorem observed (C : NNReal) (hc : 1 ≤ C) (s : St gTwo) (live : Live s) :
    probe C (cut s) ↔ signal s = true :=
  (probeIff C hc _).trans (midTest _ _ (equipped s live).1).1

theorem recombined (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (s : St gTwo) (live : Live s) :
    Executes step (rounds 2) s (after 2 s) ∧
    cls C (finish s) = cls C (after 2 s) ∧ (finish s).1 = (after 2 s).1 := by
  obtain ⟨go,e,_⟩ := repeated C hc hr s live 2
  exact ⟨go,(whole C hc hr s live).2.2.2.2.1.trans e.symm,rfl⟩

theorem fixedImpossible (C : NNReal) (hc : 1 ≤ C) :
    ¬ ∃ w : Word Fr gTwo gTwo, ∀ i j : Bool, ∃ u : St gTwo,
      Executes step w (past i j) u ∧ cls C u = cls C (cut (past i j)) := by
  rintro ⟨w,ok⟩
  obtain ⟨a,x,eq⟩ := ok false true
  obtain ⟨b,y,ne⟩ := ok false false
  have e := ResponseDependence.same_grid_after_response w (x := past false true)
    (y := past false false) rfl x y
  have same (i j : Bool) (u : St gTwo) (same : cls C u = cls C (cut (past i j))) :
      runs (writer site) u ↔ j = true := by
    rw [← probeIff C hc]
    unfold probe
    rw [(classIff C _ _).mp same]
    exact (observed C hc (past i j) (namedLive _)).trans
      (iff_of_eq (congrArg (fun b => b = true) (inputs i j).2.1))
  have on := (same false true a eq).mpr rfl
  apply Bool.false_ne_true ((same false false b ne).mp _)
  change gainPair false (b.1.2 site site) ≠ zeroJ
  rw [← e]
  exact on

theorem splitAtSix (s t : St gTwo) (hs : Live s) (ht : Live t)
    (different : signal s ≠ signal t) : (cut s).1.2 ≠ (cut t).1.2 := by
  intro eq
  apply different
  apply Bool.eq_iff_iff.mpr
  rw [← (midTest (signal s) (reset s) (equipped _ hs).1).1,
    ← (midTest (signal t) (reset t) (equipped _ ht).1).1]
  change (gainPair false ((cut s).1.2 site site) ≠ zeroJ) ↔
    (gainPair false ((cut t).1.2 site site) ≠ zeroJ)
  rw [eq]

end Seeker.FieldGate
