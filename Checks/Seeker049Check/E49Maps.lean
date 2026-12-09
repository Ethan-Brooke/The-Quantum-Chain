import Sib49Knock
import D48Carry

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

def code49 (q : Num4) := FieldNetwork.opposed q.r q.x q.y q.z
def put49 (s : Room) (q : Num4) : Room := ((s.1.1,onlyAtJ site site (code49 q)),s.2)
def read49 (j : Joint2) : Num4 := ⟨j.1.y,j.1.z,j.2.r,j.2.x⟩
def next49 (q : Num4) : Num4 :=
  ⟨-2*q.r+2*q.x,-2*q.r-2*q.x,4*q.z,-4*q.y⟩

theorem site49 (q : Num4) :
    atHome T q = ⟨4*q.x,-4*q.r,2*q.r-2*q.x-2*q.y+2*q.z,
      2*q.r+2*q.x-2*q.y-2*q.z⟩ := by
  rw [ReturnForm.transfer,matrixT.1,matrixT.2]
  apply Num4.ext <;> simp [opOn,cmul,nadd] <;> ring

theorem local49 (q r : Num4) :
    twiceQ T (onlyAtJ site site (q,r)) site site = (atHome T q,atHome T r) :=
  bothRows _ _

theorem act49 (s : Room) (q : Num4) :
    proj T (put49 s q) = code49 (next49 q) := by
  have h := repeatFormula T (put49 s q) q.r q.x q.y q.z rfl
  dsimp only at h
  rw [matrixT.1,matrixT.2] at h
  rw [h]
  apply Prod.ext <;> apply Num4.ext <;> simp [code49,next49,FieldNetwork.opposed] <;> ring

theorem nz49 (q : Num4) : code49 q = zeroJ ↔ q = blank43 := by
  simp [code49,FieldNetwork.opposed,zeroJ,blank43,Num4.ext_iff,and_assoc]

theorem live49 (q : Num4) : next49 q = blank43 ↔ q = blank43 := by
  simp only [next49,blank43,Num4.ext_iff]
  omega

theorem actual49 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (s : Room) (q : Num4) (ne : q ≠ blank43) :
    serveT C hr hq T (put49 s q) ∧
    (finishAt T (put49 s q)).1.2 = onlyAtJ site site (code49 (next49 q)) ∧
    charge Coupling.trial = keys ∧ calibration gTwo (charge Coupling.trial) = 3 := by
  have ok : proj T (put49 s q) ≠ zeroJ := by simpa only [act49,ne_eq,nz49,live49] using ne
  refine ⟨original C hc hr hq T _ ok,?_,Coupling.cost.2⟩
  rw [(finishData _ _).1,act49]

theorem test49 (C : NNReal) (hc : 1 ≤ C) (s : Room) (q : Num4) :
    InClassQO C gTwo (seat T (put49 s q)) ⟨gTwo,Coupling.trial⟩ ↔ q ≠ blank43 := by
  constructor
  · rintro ⟨⟨z,run⟩,_⟩
    obtain ⟨y,r,t⟩ := (executes_append stepQO Coupling.motion (writeServe site) _ _).mp run
    have fly : Executes stepQO Coupling.motion (seat T (put49 s q)) (seat T (cutQ T (put49 s q))) :=
      ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
       _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
    obtain rfl := uniqueQ _ r fly
    obtain ⟨_,⟨ok,_⟩,_⟩ := t
    change proj T (put49 s q) ≠ zeroJ at ok
    simpa only [act49,ne_eq,nz49,live49] using ok
  · intro h
    have hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    have hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
    refine ⟨⟨_,(actual49 C hc hr hq s q h).1.1⟩,?_⟩
    change calibration gTwo (charge Coupling.trial) ≤ _
    rw [Coupling.cost.2.1]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

theorem add49 (a b : Num4) :
    atHome T (add4 a b) = add4 (atHome T a) (atHome T b) ∧
    next49 (add4 a b) = add4 (next49 a) (next49 b) := by
  simp only [site49]
  constructor <;> apply Num4.ext <;> simp [next49,add4] <;> ring

theorem sign49 (a : Num4) :
    atHome T (iTurn a) = iTurn (atHome T a) ∧ next49 (iTurn a) = iTurn (next49 a) := by
  simp only [site49]
  constructor <;> apply Num4.ext <;> simp [next49,iTurn_apply] <;> ring

theorem span49 :
    (∃ a b, det2 (toC (atHome T a)) (toC (atHome T b)) ≠ 0) ∧
    (∃ a b, det2 (toC (next49 a)) (toC (next49 b)) ≠ 0) := by
  constructor <;> refine ⟨⟨1,0,0,0⟩,⟨0,0,1,0⟩,?_⟩ <;>
    (try simp only [site49]) <;> intro bad <;>
    (have e := congrArg Complex.re bad; norm_num [next49,toC,det2] at e)

end Seeker.Carry049
