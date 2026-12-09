import B46Lift
import B46Bound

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
open Seeker.FieldGate
open Seeker.Dispatch
open Seeker.Order
open Seeker.Interference
open APFPaper6.TwoWaysGrid (swapJ)
open Seeker.MarkPhase
open Seeker.Coupling
open Seeker.Derivation
open Seeker.Downstream APFClosedWorld.Occupant
open Seeker.RowBridge
open Seeker.FieldNetwork
open Seeker.Arrival
open Seeker.Reuse
open Seeker.Cost
open Seeker.LinkedScale
namespace Seeker.Lift046


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

open WriterBoundary (addField)
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (lap)
open APFPaper6.TwoWaysGrid (the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order)

open APFOne.RelativeRecombination (shifted secondKnock original_second_knock_executes)


open LawsOfForm (eightStep settle)
open APFMark.Inside (secondRingWire secondCellIn feedBack)

open APFOne.Quarter (LinksQ StQ stepQO actQO runsQO InClassQO)
open APFOne.FirstPairRecord (start target)
open APFSib.Links (tickSecondThrough tickThrough)

open APFPaper6.TwoWaysGrid (openAt madeF openFirstAt openSecondAt madeFirstF madeSecondF)

open APFOne.Quarter (DistQ DeltaQ renameQ forgetQ RespectsQ)
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000

open APFSib.Links (iPow iTurn trueFrom iTurn_apply)
open APFPaper6.MarkWorld (relay)
open APFPaper6.TwoWays (opOn cmul)
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000

open APFSib.Links (tickFirstThrough)
open APFOne.CornerScalar (num joint field state)

set_option maxHeartbeats 8200000
set_option maxRecDepth 64000

open Seeker.CommonFlight

open Seeker.SourceReach

open APFBridge
open APFOne.FirstPairRecord (rawJoint)
open PairedRead (roomOf kept observe)
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042 Seeker.Spectrum043 Seeker.Split044 Seeker.Reuse045

def whole46 (C : NNReal) (m : Memory) (n : ℕ) (a b : Bool) :=
  ∃ (h : Ctx) (v : Word Fr gTwo h),
    let w := (Tube038.times (n+1)).append v
    charge w = keys ∧ calibration gTwo (charge w) = 3 ∧
    InClassQO C gTwo (loadAt T T a m) ⟨h,w⟩ ∧
    ¬ InClassQO C gTwo (loadAt T T b m) ⟨h,w⟩

theorem total46 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (m : Memory) (n : ℕ) (a b : Bool) :
    whole46 C m n a b ↔ adaptive45 C (finish45 m a n) (finish45 m b n) := by
  let W := Tube038.times (n+1)
  have run (c : Bool) : Executes stepQO W (loadAt T T c m) (finish45 m c n) :=
    (every C hc hr hq T m c (n+1)).1
  have mem := memoryRun W (x := loadAt T T a m) (y := loadAt T T b m)
    ⟨rfl,rfl⟩ (run a) (run b)
  have app {h : Ctx} (v : Word Fr gTwo h) (pay : charge (W.append v) = keys)
      (c : Bool) :
      InClassQO C gTwo (loadAt T T c m) ⟨h,W.append v⟩ ↔
        InClassQO C gTwo (finish45 m c n) ⟨h,v⟩ := by
    constructor
    · rintro ⟨⟨z,r⟩,amount⟩
      obtain ⟨y,f,g⟩ := (executes_append stepQO W v _ _).mp r
      have e := uniqueQ W f (run c)
      subst y
      refine ⟨⟨z,g⟩,?_⟩
      change calibration gTwo (charge v) ≤ _
      change calibration gTwo (charge (W.append v)) ≤ _ at amount
      rw [charge_append] at amount
      have hsub : charge v ⊆ charge W ∪ charge v := Finset.subset_union_right
      apply le_trans _ amount
      unfold calibration
      exact_mod_cast Finset.card_le_card hsub
    · rintro ⟨⟨z,r⟩,_⟩
      refine ⟨⟨z,(executes_append stepQO W v _ _).mpr ⟨_,run c,r⟩⟩,?_⟩
      change calibration gTwo (charge (W.append v)) ≤ _
      rw [pay]
      exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  constructor
  · rintro ⟨h,v,bill,_,yes,no⟩
    have sub : charge v ⊆ keys := by
      rw [← bill,charge_append]
      exact Finset.subset_union_right
    have sep : separates42 C (finish45 m a n) (finish45 m b n) :=
      ⟨h,v,sub,(app v bill a).mp yes,fun r => no ((app v bill b).mpr r)⟩
    exact (decision45 C hc hr hq m n a b).1.mpr
      ((criterion42 C hc hr hq (stage m a (n+1)) (stage m b (n+1)) mem
        (keptGrid m a n) (keptGrid m b n) (occupied45 m a n) (occupied45 m b n)).1.mp sep)
  · intro h
    obtain ⟨u,_,_,bill,_,_,_,_,_,_,yes,no⟩ := (decision45 C hc hr hq m n a b).2.mp h
    let v := u.append (writeServe site)
    have pay : charge (W.append v) = keys := by
      unfold W v
      rw [charge_append,billT,bill,Finset.union_idempotent]
    have price : calibration gTwo (charge (W.append v)) = 3 := by
      rw [pay]; exact ServingMotion.exact_bill site
    exact ⟨gTwo,v,pay,price,(app v pay a).mpr yes,fun r => no ((app v pay b).mp r)⟩

theorem intact46 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (m : Memory) (n : ℕ) (a b : Bool) :
    sameWord ∈ qJoint C hq (family C hr hq) ∧
    (∀ c, serveT C hr hq T (stage m c n) ∧ met C hr hq (finish45 m c n)) ∧
    charge (Tube038.times (n+1)) = keys ∧ calibration gTwo (charge (Tube038.times (n+1))) = 3 ∧
    (whole46 C m n a b ↔ serviced42 C hr hq (stage m a (n+1)) (stage m b (n+1))) ∧
    (whole46 C m n a b → ∃ j l i k, chain42 (returned m a n) (returned m b n) j l ∧
      6 ∣ i ∧ 6 ∣ k ∧ back42 i k j ≠ zeroJ ∧ back42 i k l = zeroJ ∧
      det42 (mat42 i k) = (0,0) ∧ ¬ (covered46 i ∧ covered46 k)) := by
  have rep := allRepeats C hc T m n
  have t := total46 C hc hr hq m n a b
  refine ⟨(fixedFamily C hc hr hq m).2.1,?_,billT n,rep.2.2.2.1,
    t.trans (decision45 C hc hr hq m n a b).2,?_⟩
  · intro c
    have s := (every C hc hr hq T m c n).2
    exact ⟨s,s.2.2⟩
  · intro h
    obtain ⟨j,l,i,k,ch,u,v,x,y,z,o,_⟩ := remaining46 C hc hr hq m n a b (t.mp h)
    exact ⟨j,l,i,k,ch,u,v,x,y,z,o⟩

end Seeker.Lift046
