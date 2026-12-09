import InterferenceLinks
import Definitions.Def_APFOne_TheSignedOneWorldTheSignVariantAndTheWorldOfMarksJoined
import Definitions.Def_APFOne_TheQuarterTurnOneWorldAWaysNumberTurnedPlaceByPlaceAndTicksThatReadQuarterTurnLinks
import OrderGate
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
namespace Seeker.Interference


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

open APFOne.Signed

def liftAt (L : Links) (s : Room) : StO gTwo := ((s.1,plain,L),s.2)
def linkedCut (L : Links) (s : Room) : StO gTwo :=
  liftAt L (shiftGrid (twice s) (linked L (linked L s.1.2)))

theorem readSigned (s : Room) (L : Links) (r : held (R s)) :
    Executes stepO (beginRead (signal s)) (liftAt L s) (liftAt L (staged s)) := by
  have ok := (readRun _ _).mp (((firstContact s r).2.1 _).mpr rfl)
  generalize signal s = b at *
  cases b <;> exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨ok,rfl⟩,rfl⟩

theorem blockSigned (s : Room) (L : Links) (r : held (R s)) (F : JField) :
    Executes stepO (segment (signal s) true) (liftAt L (shiftGrid s F))
      (liftAt L (shiftGrid (hand s) (linked L F))) := by
  have hs : held (R (shiftGrid s F)) := r
  have rd := readSigned (shiftGrid s F) L hs
  have w : Executes stepO (weave true) (liftAt L (staged (shiftGrid s F)))
      (liftAt L (shiftGrid (hand s) (linked L F))) :=
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
    _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  exact (executes_append stepO _ _ _ _).mpr ⟨_,rd,w⟩

theorem sixSigned (s : Room) (L : Links) (r : held (R s)) :
    Executes stepO (part s true) (liftAt L s) (linkedCut L s) := by
  exact (executes_append stepO _ _ _ _).mpr
    ⟨_,blockSigned s L r s.1.2,blockSigned (hand s) L (savedRings s r).2.1 _⟩

theorem comparison (s : Room) (live : Live s) (r : held (R s)) :
    Executes stepO (part s true) (liftAt plain s) (linkedCut plain s) ∧
    Executes stepO (part s true) (liftAt sheet s) (linkedCut sheet s) ∧
    runsO (writer site) (linkedCut plain s) ∧ ¬ runsO (writer site) (linkedCut sheet s) ∧
    (linkedCut plain s).2 = (linkedCut sheet s).2 ∧
    (linkedCut plain s).1.1.1 = (linkedCut sheet s).1.1.1 ∧
    charge (part s true) ⊆ keys := by
  refine ⟨sixSigned s plain r,sixSigned s sheet r,(writerAtSix true s live).mpr rfl,?_,rfl,rfl,
    partCost _ _⟩
  obtain ⟨_,_,j,loc,_⟩ := live
  change ¬ gainPair false (linked sheet (linked sheet s.1.2) site site) ≠ zeroJ
  rw [loc,reversedHome]
  exact fun h => h rfl

end Seeker.Interference
