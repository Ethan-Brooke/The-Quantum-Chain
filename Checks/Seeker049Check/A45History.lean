import A45Bill
import A45Family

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
namespace Seeker.Reuse045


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042 Seeker.Spectrum043 Seeker.Split044

theorem mem45 (m : Memory) (n : ℕ) :
    memoryEq (finish45 m false n) (finish45 m true n) :=
  (allRepeats 1 le_rfl T m n).2.2.2.2.2

def history45 (C : NNReal) (hq : RespectsQ C) (m : Memory) (b : Bool) :=
  fun n => view45 C hq (finish45 m b n)

theorem same45 (C : NNReal) (hq : RespectsQ C) (m : Memory) :
    history45 C hq m false = history45 C hq m true :=
  funext fun n => equal45 C hq (mem45 m n)

theorem noDecoder45 (C : NNReal) (hq : RespectsQ C) (m : Memory) :
    ¬ ∃ f : (ℕ → QTask C hq → Bool) → Bool, ∀ b, f (history45 C hq m b) = b := by
  rintro ⟨f,s⟩
  have e := s false
  rw [same45,s true] at e
  contradiction

theorem noDemand45 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (S : Finset (QTask C hq)) (w : Pr gTwo)
    (full : w ∈ qJoint C hq (family C hr hq))
    (pay : calibration gTwo (resource gTwo w.val) ≤ 3) (more : w ∈ qJoint C hq S)
    (m : Memory) (b : Bool) (n : ℕ) :
    sameWord ∈ qJoint C hq S ∧ serveT C hr hq T (stage m b n) ∧
    met C hr hq (finish45 m b n) ∧ (∀ t ∈ S, view45 C hq (finish45 m b n) t = true) ∧
    charge (Tube038.times (n+1)) = keys ∧ calibration gTwo (charge (Tube038.times (n+1))) = 3 ∧
    InClassQO C gTwo (loadAt T T b m) ⟨gTwo,Tube038.times (n+1)⟩ := by
  obtain ⟨sub,member,_⟩ := noExtra45 C hc hr hq S w full pay more
  have s := (every C hc hr hq T m b n).2
  have done : met C hr hq (finish45 m b n) := s.2.2
  have rep := allRepeats C hc T m n
  exact ⟨member,s,done,fun t h => done t (sub h),rep.2.2.1,rep.2.2.2.1,
    (rep.2.2.2.2.1 b).2⟩

theorem occupied45 (m : Memory) (b : Bool) (n : ℕ) : live42 (returned m b n) :=
  ⟨rfl,(Tube038.live m b n).1⟩

theorem pairGuard45 (m : Memory) (b : Bool) (n : ℕ) :
    seed42 ((finish45 m b n).1.1.2 site site) ≠ zeroJ := by
  change seed42 ((stage m b (n+1)).1.2 site site) ≠ zeroJ
  rw [keptGrid]
  simpa only [onlyAtJ,if_true,true_and] using
    (show seed42 (returned m b n) ≠ zeroJ from (occupied45 m b n).2)

end Seeker.Reuse045
