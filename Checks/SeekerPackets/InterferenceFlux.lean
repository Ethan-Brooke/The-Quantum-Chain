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

open APFOne.Quarter (LinksQ ofSign turnLinksAll)

def loopXZ (L : LinksQ) : ZMod 4 :=
  L 0 site + L 2 (MarkGrid.ahead 0 site) - L 0 (MarkGrid.ahead 2 site) - L 2 site

theorem frameInvariant (g : V3 → ZMod 4) (L : LinksQ) :
    loopXZ (turnLinksAll g L) = loopXZ L := by
  simp only [loopXZ,turnLinksAll,APFSib.Links.turnLinks,MarkGrid.ahead]
  abel

theorem fluxDifference :
    loopXZ (ofSign plain) = 0 ∧ loopXZ (ofSign sheet) = 2 := by
  exact ⟨rfl,rfl⟩

theorem distinctFrames (g g' : V3 → ZMod 4) :
    turnLinksAll g (ofSign plain) ≠ turnLinksAll g' (ofSign sheet) := by
  intro e
  have h := congrArg loopXZ e
  rw [frameInvariant,frameInvariant,fluxDifference.1,fluxDifference.2] at h
  exact (by decide : (0 : ZMod 4) ≠ 2) h

theorem fixedEdge {g h : Ctx} (f : Fr g h) (x : StO g) :
    (actO f x).1.2 = x.1.2 := by
  cases f with
  | grid _ t => cases t <;> rfl
  | marks => rfl
  | knockBoth => rfl

theorem fixedLinks {g h : Ctx} (w : Word Fr g h) {x : StO g} {y : StO h}
    (run : Executes stepO w x y) : y.1.2 = x.1.2 := by
  induction w with
  | nil => cases run; rfl
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,rest⟩ := run
    exact (ih rest).trans (fixedEdge f _)

theorem fixedQuarterEdge {g h : Ctx} (f : Fr g h) (x : Quarter.StQ g) :
    (Quarter.actQO f x).1.2 = x.1.2 := by
  cases f with
  | grid _ t => cases t <;> rfl
  | marks => rfl
  | knockBoth => rfl

theorem fixedQuarterLinks {g h : Ctx} (w : Word Fr g h)
    {x : Quarter.StQ g} {y : Quarter.StQ h}
    (run : Executes Quarter.stepQO w x y) : y.1.2 = x.1.2 := by
  induction w with
  | nil => cases run; rfl
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,rest⟩ := run
    exact (ih rest).trans (fixedQuarterEdge f _)

end Seeker.Interference
