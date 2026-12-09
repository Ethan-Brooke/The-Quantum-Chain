import FieldSwitch
import FieldWitness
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

/-- A proposed wiring sends each positive native read to a grid schedule.
    This extra choice is not a constructor of Fr. -/
def circuit (wire : Bool → Bool) (b : Bool) :=
  (arm b).append ((front (wire b)).append (resumeAt (wire b)))
def view (wire : Bool → Bool) (s : St gTwo) :=
  point (wire (signal s)) (reset s)

theorem anyWiring (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (wire : Bool → Bool) (s : St gTwo) (live : Live s) :
    Executes step (circuit wire (selected s)) s (finish s) ∧
    InClass C gTwo s ⟨gTwo,circuit wire (selected s)⟩ ∧
    Executes step ((arm (selected s)).append (front (wire (selected s)))) s (view wire s) ∧
    Executes step (resumeAt (wire (selected s))) (view wire s) (finish s) ∧
    (probe C (view wire s) ↔ wire (signal s) = true) ∧
    satisfies C hr (finish s) ∧
    charge (circuit wire (selected s)) = resource gTwo (pKeepTwo site).val := by
  rw [choice]
  let i := wire (signal s)
  have a := (equipped _ live).1
  have read := (armed s (reset s) live (signal s)).mpr ⟨rfl,rfl⟩
  have go := sixExec i (reset s)
  have tail : Executes step (resumeAt i) (view wire s) (finish s) :=
    (executes_append step _ _ _ _).mpr ⟨_,rejoin i (reset s),
      (executes_append step _ _ _ _).mpr
        ⟨_,converge C hc hr _ a,(cycleServes C hc hr _ (survives _ a)).2.1⟩⟩
  have all : Executes step (circuit wire (signal s)) s (finish s) :=
    (executes_append step _ _ _ _).mpr
      ⟨_,read,(executes_append step _ _ _ _).mpr ⟨_,go,tail⟩⟩
  have e : charge (circuit wire (signal s)) = resource gTwo (pKeepTwo site).val := by
    have z := price i
    rw [path,beginAt,charge_append,charge_append,armBill,Finset.union_assoc] at z
    rw [circuit,charge_append,charge_append,armBill]
    exact z
  refine ⟨all,⟨⟨_,all⟩,?_⟩,(executes_append step _ _ _ _).mpr ⟨_,read,go⟩,
    tail,(probeIff C hc _).trans (midTest i _ a).1,(whole C hc hr _ live).2.2.1,e⟩
  change calibration gTwo (charge (circuit _ _)) ≤ _
  rw [e]; exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

theorem faithfulIff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (wire : Bool → Bool) :
    (∀ s : St gTwo, Live s → (probe C (view wire s) ↔ signal s = true)) ↔ wire = id := by
  have test (s : St gTwo) (a : Live s) := (anyWiring C hc hr wire s a).2.2.2.2.1
  constructor
  · intro ok
    funext i
    have z := Bool.eq_iff_iff.mpr ((test (past false i) (namedLive _)).symm.trans
      (ok (past false i) (namedLive _)))
    rw [show signal (past false i) = i from (inputs false i).2.1] at z
    exact z
  · rintro rfl s live
    exact test s live

/-- Count any controller address support explicitly, even off the selected path. -/
noncomputable def completeBill (extra : Finset (Rec gTwo)) :=
  (charge (path false) ∪ charge (path true)) ∪ extra

theorem exactBudget (extra : Finset (Rec gTwo)) :
    completeBill extra = resource gTwo (pKeepTwo site).val ↔
      extra ⊆ resource gTwo (pKeepTwo site).val := by
  rw [completeBill,totalBill.1,Finset.union_eq_left]

theorem additionalKey (r : Rec gTwo) (fresh : r ∉ resource gTwo (pKeepTwo site).val) :
    calibration gTwo (completeBill {r}) = 4 := by
  rw [completeBill,totalBill.1,Finset.union_singleton]
  have e := ServingMotion.exact_bill site
  unfold calibration at *
  rw [Finset.card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one,e]
  norm_num

end Seeker.FieldGate
