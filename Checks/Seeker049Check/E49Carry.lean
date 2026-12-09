import Sib49Knock
import E49Maps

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
namespace Seeker.Carry049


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042 Seeker.Spectrum043 Seeker.Split044 Seeker.Reuse045 Seeker.Lift046 Seeker.Filter047 Seeker.Pull048

open APFPaper6.TwoWays (Joint2)
open APFSib.CarryingAndTheKnock (toC cm add4 det2)

def profile49 (C : NNReal) (x : StQ gTwo) (v : WordFrom Fr gTwo) :=
  charge v.2 ⊆ keys ∧ InClassQO C gTwo x v

def same49 (C : NNReal) (s : Room) (a b : Num4) :=
  APFB01.physicalClass (profile49 C) (seat T (put49 s a)) =
  APFB01.physicalClass (profile49 C) (seat T (put49 s b))

theorem eq49 (C : NNReal) (x y : StQ gTwo) :
    APFB01.physicalClass (profile49 C) x = APFB01.physicalClass (profile49 C) y ↔
    ¬ separates42 C x y ∧ ¬ separates42 C y x := by
  constructor
  · intro h
    have e : profile49 C x = profile49 C y :=
      congrArg (Quot.lift (profile49 C) (fun _ _ k => k)) h
    constructor
    · rintro ⟨g,v,p,t,u⟩
      have k : profile49 C x ⟨g,v⟩ := ⟨p,t⟩
      rw [e] at k
      exact u k.2
    · rintro ⟨g,v,p,t,u⟩
      have k : profile49 C y ⟨g,v⟩ := ⟨p,t⟩
      rw [← e] at k
      exact u k.2
  · rintro ⟨a,b⟩
    apply Quot.sound
    change profile49 C x = profile49 C y
    funext ⟨g,v⟩
    apply propext
    exact ⟨fun h => ⟨h.1,Classical.byContradiction fun k => a ⟨g,v,h.1,h.2,k⟩⟩,
      fun h => ⟨h.1,Classical.byContradiction fun k => b ⟨g,v,h.1,h.2,k⟩⟩⟩

theorem empty49 (C : NNReal) (hc : 1 ≤ C) (s : Room) (a b : Num4)
    (h : same49 C s a b) : a ≠ blank43 ↔ b ≠ blank43 := by
  have r := (eq49 C _ _).mp h
  have pay : charge Coupling.trial ⊆ keys := by rw [Coupling.cost.2.1]
  rw [← test49 C hc s a,← test49 C hc s b]
  exact ⟨fun f => Classical.byContradiction fun g => r.1 ⟨_,_,pay,f,g⟩,
    fun f => Classical.byContradiction fun g => r.2 ⟨_,_,pay,f,g⟩⟩

theorem pull49 (C : NNReal) (hc : 1 ≤ C) (s : Room) (a b : Num4)
    (ha : a ≠ blank43) (hb : b ≠ blank43)
    (e : separates42 C (seat T (put49 s (next49 a))) (seat T (put49 s (next49 b)))) :
    separates42 C (seat T (put49 s a)) (seat T (put49 s b)) := by
  have hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  have hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
  have live (q : Num4) (h : q ≠ blank43) : live42 (code49 (next49 q)) :=
    ⟨rfl,fun r => h ((live49 q).mp ((nz49 _).mp r))⟩
  have cut := necessary42 C (seat T (put49 s (next49 a))) (seat T (put49 s (next49 b))) ⟨rfl,rfl⟩ rfl rfl rfl rfl (live a ha) (live b hb) e
  have on := actual49 C hc hr hq s a ha
  have off := actual49 C hc hr hq s b hb
  obtain ⟨v,x,y,pay,_,_,_,_,_,_,yes,no⟩ :=
    sufficient42 C hc hr hq _ _ on.2.1 off.2.1 cut
  let w := v.append (writeServe site)
  have cost : charge (Coupling.trial.append w) = keys := by
    unfold w
    rw [charge_append,Coupling.cost.2.1,pay,Finset.union_idempotent]
  refine ⟨gTwo,Coupling.trial.append w,by rw [cost],?_,?_⟩
  · obtain ⟨⟨z,t⟩,_⟩ := yes
    refine ⟨⟨z,(executes_append stepQO Coupling.trial w _ _).mpr ⟨_,on.1.1,t⟩⟩,?_⟩
    change calibration gTwo (charge (Coupling.trial.append w)) ≤ _
    rw [cost]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · rintro ⟨⟨z,r⟩,_⟩
    obtain ⟨u,k,t⟩ := (executes_append stepQO Coupling.trial w _ _).mp r
    obtain rfl := uniqueQ _ k off.1.1
    apply no
    refine ⟨⟨z,t⟩,?_⟩
    change calibration gTwo (charge (v.append (writeServe site))) ≤ _
    rw [pay]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

theorem carry49 (C : NNReal) (hc : 1 ≤ C) (s : Room) (a b : Num4)
    (h : same49 C s a b) : same49 C s (next49 a) (next49 b) := by
  have zero := empty49 C hc s a b h
  by_cases ha : a = blank43
  · have hb : b = blank43 := Classical.byContradiction fun nz => zero.mpr nz ha
    rw [ha,hb]
    rfl
  have hb := zero.mp ha
  have f := (eq49 C _ _).mp h
  exact (eq49 C _ _).mpr ⟨fun t => f.1 (pull49 C hc s a b ha hb t),
    fun t => f.2 (pull49 C hc s b a hb ha t)⟩

end Seeker.Carry049
