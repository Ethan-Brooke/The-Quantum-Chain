import TwoSitesRows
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
namespace Seeker.FieldNetwork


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
set_option maxHeartbeats 6000000

abbrev PairBits := Bool × Bool
abbrev Network := PairBits × PairBits
def sense (j : TwoWays.Joint2) : PairBits :=
  (decide (gainPair false j ≠ zeroJ),decide (TwoWays.gainSecond true j ≠ zeroJ))
def sample (F : JField) : Network := (sense (F site site),sense (F site corner))
def exchange (z : Network) : Network := (z.2,(z.1.2,z.1.1))
def vacant : PairBits := (false,false)

theorem readsWriter (s : Room) : (sample s.1.2).1.1 = true ↔ ready s :=
  decide_eq_true_iff

theorem eastSwap (a b c d : ℤ) :
    sense (east a b c d) = ((sense (opposed a b c d)).2,(sense (opposed a b c d)).1) := by
  apply Prod.ext <;> apply Bool.eq_iff_iff.mpr <;>
    simp [sense,opposed,east,gainPair,TwoWays.gainSecond,MarkWorld.partOn,zeroJ,Prod.ext_iff]
  omega

theorem backSame (a b c d : ℤ) :
    sense (back a b c d) = sense (east a b c d) := by
  apply Prod.ext <;> apply Bool.eq_iff_iff.mpr <;>
    simp [sense,back,east,gainPair,TwoWays.gainSecond,MarkWorld.partOn,zeroJ,Prod.ext_iff] <;> omega

theorem startCode (a b c d : ℤ) :
    sample (launch a b c d) = (sense (opposed a b c d),vacant) := rfl

theorem movingCode (a b c d : ℤ) :
    let F := launch a b c d
    sample (passage relayLink F) = exchange (sample F) ∧
    sample (twiceQ relayLink F) = exchange (sample (passage relayLink F)) := by
  obtain ⟨h,e,r,v⟩ := transportTable a b c d
  dsimp only
  rw [startCode]
  unfold sample
  rw [h,e,r,v,backSame,eastSwap]
  exact ⟨rfl,rfl⟩

theorem afterFour (z : Network) : exchange (exchange (exchange (exchange z))) = z := rfl

theorem admittedFamily {F : JField} (h : ∃ a b c d, F = launch a b c d) :
    sample (passage relayLink F) = exchange (sample F) ∧
    sample (twiceQ relayLink F) = exchange (sample (passage relayLink F)) := by
  obtain ⟨a,b,c,d,rfl⟩ := h
  exact movingCode a b c d

theorem inFamily (a : Bool) (m : Memory) : ∃ b c d e, (released a m).1.2 = launch b c d e := by
  rw [heldField]
  cases a
  · exact ⟨4,0,4,4,rfl⟩
  · exact ⟨-4,0,0,0,rfl⟩

end Seeker.FieldNetwork
