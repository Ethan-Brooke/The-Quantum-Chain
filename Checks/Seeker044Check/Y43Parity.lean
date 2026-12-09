import X42Signs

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

open APFPaper6.TwoWays (Joint2)
open Seeker.Coupling (height neighbors)
def blank43 : Num4 := ⟨0,0,0,0⟩

theorem voidHop43 (k : Fin 3) (F : Field) (q : V3)
    (a : F (MarkGrid.behind k q) = blank43) (b : F (MarkGrid.ahead k q) = blank43) :
    hop T k F q = blank43 := by
  unfold hop tickThrough
  rw [a,b]
  have e : relay blank43 = blank43 := by rfl
  have z (n : ZMod 4) : iPow n blank43 = blank43 :=
    Function.iterate_fixed (show iTurn blank43 = blank43 by rfl) n.val
  simp only [e,z]
  rfl

theorem parity43 (F : Field) (start0 : ∀ p, p ≠ site → F p = blank43)
    (n : ℕ) (p : V3) (wrong : height p % 2 ≠ (n : ℤ) % 2) : fly42 F n p = blank43 := by
  induction n generalizing p with
  | zero =>
    exact start0 p (fun e => wrong (by subst p; rfl))
  | succ n ih =>
    rw [fly42]
    apply voidHop43
    · apply ih
      rw [(neighbors _ _).1]
      omega
    · apply ih
      rw [(neighbors _ _).2]
      omega

theorem odd43 (n : ℕ) (odd : n % 2 = 1) :
    up42 n site = blank43 ∧ down42 n site = blank43 := by
  have wrong : height site % 2 ≠ (n : ℤ) % 2 := by
    change (0:ℤ) ≠ (n : ℤ) % 2
    omega
  exact ⟨parity43 Seeker.Return.north (by intro p h; simp [Seeker.Return.north,MarkGrid.onlyAt,h,blank43]) n site wrong,
    parity43 Seeker.Return.south (by intro p h; simp [Seeker.Return.south,MarkGrid.onlyAt,h,blank43]) n site wrong⟩

theorem round43 (n : ℕ) : (axis42 n).val = n % 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [axis42,Fin.add_def]
    change ((axis42 n).val + 1) % 3 = _
    rw [ih]
    omega

theorem periods43 (i k : ℕ) (a : axis42 i = 0) (b : axis42 k = 0)
    (nz : mat42 i k ≠ (((0,0),(0,0)),((0,0),(0,0)))) : 6 ∣ i ∧ 6 ∣ k := by
  have f : i % 3 = 0 := (round43 i).symm.trans (congrArg Fin.val a)
  have g : k % 3 = 0 := (round43 k).symm.trans (congrArg Fin.val b)
  have x : i % 2 ≠ 1 := by
    intro e
    apply nz
    simp [mat42,(odd43 i e).1,(odd43 i e).2,blank43,mul42]
  have y : k % 2 ≠ 1 := by
    intro e
    apply nz
    simp [mat42,(odd43 k e).1,(odd43 k e).2,blank43,mul42]
  omega

end Seeker.Spectrum043
