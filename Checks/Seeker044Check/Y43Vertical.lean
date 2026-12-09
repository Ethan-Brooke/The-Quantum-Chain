import Y43Local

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
namespace Seeker.Spectrum043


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042

open APFOne.Mirror

theorem vertical43 (q : V3) (F : Field) (same : lift43 F = F)
    (nz : F q ≠ blank43) (w : List OneStep) :
    runThrough T w F ≠ local43 q F := by
  intro eq
  rcases dichotomy43 w with a|⟨b,u⟩
  · have z := a F
    rw [same,eq] at z
    have neq : shift43 q ≠ q := fun E => by
      have g := congrArg V3.z E
      simp [shift43] at g
    have m := congrFun z q
    have f : F (shift43 q) = F q := congrFun same q
    simp [local43,lift43,neq,f] at m
    apply nz
    have r := congrArg Num4.r m
    have x := congrArg Num4.x m
    have y := congrArg Num4.y m
    have t := congrArg Num4.z m
    simp only [iTurn_apply] at r x y t
    apply Num4.ext <;> simp only [blank43] <;> omega
  · have climb (n : ℕ) : F ⟨q.x,q.y,q.z+n⟩ = F q := by
      induction n with
      | zero => simp
      | succ n ih =>
        have f := congrFun same ⟨q.x,q.y,q.z+n⟩
        simp only [lift43,shift43] at f
        rw [Nat.cast_succ,← add_assoc,f,ih]
    let n := (b-q.z).toNat+1
    let p : V3 := ⟨q.x,q.y,q.z+n⟩
    have hp : b < p.z := by dsimp [p,n]; omega
    have ne : p ≠ q := by
      intro e
      have g := congrArg V3.z e
      dsimp [p,n] at g
      omega
    have m := u F p hp
    rw [eq] at m
    simp only [local43,if_neg ne] at m
    exact nz ((climb n).symm.trans m)

theorem constant43 (q : V3) (v : Num4) (nz : v ≠ blank43) (w : List OneStep) :
    runThrough T w (fun _ => v) ≠ local43 q (fun _ => v) :=
  vertical43 q _ rfl nz w

#print axioms Seeker.Spectrum043.vertical43
#print axioms Seeker.Spectrum043.constant43

end Seeker.Spectrum043
