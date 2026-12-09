import Sib49Knock
import E49Carry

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

def single49 (s : Room) (q : Num4) : Room := ((s.1.1,onlyAtJ site site (q,blank43)),s.2)

theorem scale49 (C : NNReal) (s : Room) (u : Amp) (hu : u ≠ (0,0)) (a : Num4) :
    InClassQO C gTwo (seat T (single49 s (num u a))) =
      InClassQO C gTwo (seat T (single49 s a)) ∧
    InClassQO C gTwo (seat T (put49 s (num u a))) =
      InClassQO C gTwo (seat T (put49 s a)) := by
  have eq (j : Joint2) :
      seat T ((s.1.1,onlyAtJ site site (joint u j)),s.2) =
        rescale u (seat T ((s.1.1,onlyAtJ site site j),s.2)) := by
    refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl
    exact CornerScalar.localized _ _ _ _
  have r : (num u a,blank43) = joint u (a,blank43) := by
    simp [joint,num,blank43,cmul]
  have t : code49 (num u a) = joint u (code49 a) := by
    apply Prod.ext <;> apply Num4.ext <;> simp [code49,num,joint,cmul,FieldNetwork.opposed]
  constructor
  · unfold single49
    rw [r,eq,LinkedScale.profile C u hu]
  · unfold put49
    rw [t,eq,LinkedScale.profile C u hu]

theorem sameScale49 (C : NNReal) (s : Room) (u : Amp) (hu : u ≠ (0,0)) (a : Num4) :
    same49 C s (num u a) a := by
  apply Quot.sound
  change profile49 C _ = profile49 C _
  funext v
  unfold profile49
  rw [(scale49 C s u hu a).2]

theorem knock49 (C : NNReal) (s : Room) (a : Num4) : same49 C s (iTurn a) a := by
  have e : iTurn a = num (0,1) a := by
    apply Num4.ext <;> simp [iTurn_apply,num,cmul]
  rw [e]
  exact sameScale49 C s _ (by decide) a

theorem weight49 (C : NNReal) (s : Room) :
    ∃ a b : Num4, same49 C s a b ∧
      InClassQO C gTwo (seat T (single49 s a)) = InClassQO C gTwo (seat T (single49 s b)) ∧
      InClassQO C gTwo (seat T (put49 s a)) = InClassQO C gTwo (seat T (put49 s b)) ∧
      TurnRule3.weight a = 4 ∧ TurnRule3.weight b = 1 := by
  refine ⟨_,APFBridge.e1,sameScale49 C s (2,0) (by decide) APFBridge.e1,
    (scale49 C s (2,0) (by decide) _).1,(scale49 C s (2,0) (by decide) _).2,?_,?_⟩ <;> decide

def multiple49 (C : NNReal) (s : Room) :=
  ∀ a b, same49 C s a b → ∃ c : ℂ, toC a = cm c (toC b)

theorem sib49 (C : NNReal) (hc : 1 ≤ C) (s : Room) (h : multiple49 C s) :
    (∀ q, next49 (iTurn q) = iTurn (next49 q)) ∨
    (∀ q, next49 (iTurn q) = iTurn (iTurn (iTurn (next49 q)))) :=
  APFSib.CarryingAndTheKnock.a_carrying_of_B01s_objects_that_adds_goes_with_the_quarter_turn_up_to_the_hand
    (same49 C s) next49 (knock49 C s) (carry49 C hc s) h (fun a b => (add49 a b).2) span49.2

theorem enough49 (C : NNReal) (hc : 1 ≤ C) (s : Room)
    (nonzero : ∀ a b, a ≠ blank43 → b ≠ blank43 → same49 C s a b →
      ∃ c : ℂ, toC a = cm c (toC b)) : multiple49 C s := by
  intro a b h
  by_cases ne : a = blank43
  · subst a
    exact ⟨0,by simp [toC,blank43,cm]⟩
  exact nonzero _ _ ne ((empty49 C hc s a b h).mp ne) h

end Seeker.Carry049
