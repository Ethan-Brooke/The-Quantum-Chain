import ArrivalResult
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
namespace Seeker.Reuse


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

/-- The bit is a predicate on the actual field. It is never fed to the dynamics. -/
def mode (s : Room) (live : Bool) : Prop :=
  ∃ a b c d : ℤ, s.1.2 = FieldNetwork.launch a b c d ∧
    FieldNetwork.opposed a b c d ≠ zeroJ ∧ ((c ≠ 0 ∨ d ≠ 0) ↔ live = true)

def leg (late : Bool) := if late then motion.append Coupling.trial else Coupling.trial
def enter (late : Bool) (s : Room) := if late then cutQ relayLink s else s
def leave (late : Bool) (s : Room) := nextRoom (enter late s)
def permit (late live : Bool) := late = true ∨ live = true

theorem price (late : Bool) : charge (leg late) = keys := by
  cases late
  · exact Coupling.cost.2.1
  · exact laterKeys

theorem gates (C : NNReal) (hc : 1 ≤ C) {s : Room} {live : Bool} (h : mode s live)
    (late : Bool) :
    (InClassQO C gTwo (put relayLink s) ⟨gTwo,leg late⟩ ↔ permit late live) ∧
    (Downstream.signal (enter late s) ≠ zeroJ ↔ permit late live) := by
  obtain ⟨a,b,c,d,shape,nz,bits⟩ := h
  obtain ⟨short,_,long⟩ := everyNonzero C hc s a b c d shape
  cases late
  · have sig : Downstream.signal s ≠ zeroJ ↔ c ≠ 0 ∨ d ≠ 0 := by
      unfold Downstream.signal
      rw [shape]
      exact shortGuard a b c d
    have eq : permit false live ↔ live = true := by simp [permit]
    exact ⟨short.trans (bits.trans eq.symm),sig.trans (bits.trans eq.symm)⟩
  · have sig : Downstream.signal (cutQ relayLink s) ≠ zeroJ := by
      change gainPair false (twiceQ relayLink (twiceQ relayLink s.1.2) site site) ≠ zeroJ
      rw [shape]
      exact (longGuard a b c d).mpr nz
    exact ⟨iff_of_true (long.mpr nz) (.inl rfl),iff_of_true sig (.inl rfl)⟩

theorem shortField (s : Room) (a b c d : ℤ) (shape : s.1.2 = FieldNetwork.launch a b c d) :
    (leave false s).1.2 = FieldNetwork.launch 0 0 (-2*c+2*d) (-2*c-2*d) := by
  change (nextRoom s).1.2 = _
  rw [(afterWriter s).1]
  unfold Downstream.signal
  rw [shape,(transportTable a b c d).2.2.1]
  rfl

theorem longField (s : Room) (a b c d : ℤ) (shape : s.1.2 = FieldNetwork.launch a b c d) :
    (leave true s).1.2 = FieldNetwork.launch (-18*a+6*b) (-6*a-18*b) (8*d) (-8*c) := by
  change (nextRoom (cutQ relayLink s)).1.2 = _
  rw [(afterWriter (cutQ relayLink s)).1]
  change onlyAtJ site site (gainPair false (twiceQ relayLink (twiceQ relayLink s.1.2) site site)) = _
  rw [shape,longGain]
  rfl

theorem preserved {s : Room} {live : Bool} (h : mode s live)
    (late : Bool) (ok : permit late live) : mode (leave late s) live := by
  obtain ⟨a,b,c,d,e,nz,bits⟩ := h
  cases late
  · have v := bits.mpr (ok.resolve_left (by decide))
    refine ⟨_,_,_,_,shortField s a b c d e,?_,?_⟩
    · simp [FieldNetwork.opposed,zeroJ,Prod.ext_iff]
      omega
    · exact Iff.trans (by omega : -2*c+2*d ≠ 0 ∨ -2*c-2*d ≠ 0 ↔ c ≠ 0 ∨ d ≠ 0) bits
  · refine ⟨_,_,_,_,longField s a b c d e,?_,?_⟩
    · rw [← longGain]
      exact (longGuard a b c d).mpr nz
    · exact Iff.trans (by omega : 8*d ≠ 0 ∨ -8*c ≠ 0 ↔ c ≠ 0 ∨ d ≠ 0) bits

end Seeker.Reuse
