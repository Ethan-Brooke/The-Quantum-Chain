import Sib49Knock
import E49Scale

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

set_option maxHeartbeats 480000

def packet49 (m : Memory) (b : Bool) (n : ℕ) := read49 (returned m b n)

theorem decoded49 (m : Memory) (b : Bool) (n : ℕ) :
    code49 (packet49 m b n) = returned m b n := (occupied45 m b n).1

theorem joined49 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (m : Memory) (b : Bool) (n : ℕ) :
    put49 (stage m b (n+1)) (packet49 m b n) = stage m b (n+1) ∧
    packet49 m b (n+1) = next49 (packet49 m b n) ∧
    sameWord ∈ qJoint C hq (family C hr hq) ∧
    serveT C hr hq T (stage m b (n+1)) ∧ met C hr hq (finish45 m b (n+1)) ∧
    charge (Tube038.times (n+2)) = keys ∧ calibration gTwo (charge (Tube038.times (n+2))) = 3 ∧
    InClassQO C gTwo (loadAt T T b m) ⟨gTwo,Tube038.times (n+2)⟩ := by
  have srv := (every C hc hr hq T m b (n+1)).2
  have rep := allRepeats C hc T m (n+1)
  refine ⟨?_,?_,(fixedFamily C hc hr hq m).2.1,srv,srv.2.2,rep.2.2.1,rep.2.2.2.1,
    (rep.2.2.2.2.1 b).2⟩
  · refine Prod.ext (Prod.ext rfl ?_) rfl
    exact (congrArg (onlyAtJ site site) (decoded49 m b n)).trans (keptGrid m b n).symm
  · exact congrArg read49 (retry39 m b n)

theorem compare49 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (s : Room) (a b : Num4) (x y : Joint2) (ea : code49 a = x) (eb : code49 b = y)
    (la : live42 x) (lb : live42 y) :
    separates42 C (seat T (put49 s a)) (seat T (put49 s b)) ↔ break42 x y := by
  subst x y
  have f : memoryEq (seat T (put49 s a)) (seat T (put49 s b)) := ⟨rfl,rfl⟩
  exact (criterion42 C hc hr hq (put49 s a) (put49 s b) f rfl rfl la lb).1

theorem decision49 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (s : Room) (m : Memory) (n : ℕ) (a b : Bool) :
    separates42 C (seat T (put49 s (packet49 m a n))) (seat T (put49 s (packet49 m b n))) ↔
    whole46 C m n a b := by
  have e := compare49 C hc hr hq s _ _ _ _ (decoded49 m a n) (decoded49 m b n)
    (occupied45 m a n) (occupied45 m b n)
  exact e.trans (((total46 C hc hr hq m n a b).trans (decision45 C hc hr hq m n a b).1).symm)

theorem alternatives49 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (s : Room) (m : Memory) (n : ℕ) :
    ¬ same49 C s (packet49 m true n) (packet49 m false n) ↔
      whole46 C m n true false ∨ whole46 C m n false true := by
  unfold same49
  rw [eq49,decision49 C hc hr hq,decision49 C hc hr hq]
  exact not_and_or.trans (or_congr not_not not_not)

theorem different49 (m : Memory) (n : ℕ) :
    ¬ ∃ c : ℂ, toC (packet49 m true n) = cm c (toC (packet49 m false n)) := by
  rintro ⟨c,h⟩
  have e := congrArg Prod.fst h
  have z := (upper45 m false n).mpr rfl
  simp only [upper39,Prod.mk.injEq] at z
  change ((returned m true n).1.y : ℂ) + ((returned m true n).1.z : ℂ) * Complex.I = c * (((returned m false n).1.y : ℂ) + ((returned m false n).1.z : ℂ) * Complex.I) at e
  rw [z.1,z.2] at e
  simp only [Int.cast_zero,zero_mul,add_zero,mul_zero] at e
  have u := congrArg Complex.re e
  have v := congrArg Complex.im e
  simp at u v
  exact Bool.noConfusion ((upper45 m true n).mp (Prod.ext u v))

theorem priceOfRays49 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (s : Room) (h : multiple49 C s) (m : Memory) (n : ℕ) :
    whole46 C m n true false ∨ whole46 C m n false true :=
  (alternatives49 C hc hr hq s m n).mp fun e => different49 m n (h _ _ e)

end Seeker.Carry049
