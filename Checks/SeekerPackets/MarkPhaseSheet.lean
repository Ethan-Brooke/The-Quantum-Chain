import MarkPhaseService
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
namespace Seeker.MarkPhase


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

def direct (F : JField) := gainPair false (fly F site site)
def contribution (b : Bool) (F : JField) := direct (portion b F)

theorem shortRule (F : JField) (fixed : M F = F) :
    contribution true F = contribution false F ∧
    (direct F = zeroJ ↔ contribution false F = zeroJ) := by
  have a := sameArrival _ _ (opposite F fixed)
  rw [secondLap] at a
  have e : contribution true F = contribution false F :=
    (atWriterSite _).symm.trans (congrArg (gainPair false) a)
  have split : F = addField (portion false F) (portion true F) := by
    funext p q
    cases h : upper q <;> simp [addField,portion,h,TwoWays.jadd,nadd,zeroJ]
  have sum : direct F = TwoWays.jadd (contribution false F) (contribution true F) := by
    conv => lhs; rw [split]
    simp only [contribution,direct,fly,(tickAdd _ _ _).2]
    rfl
  rw [sum,e,twiceZero]
  exact ⟨rfl,Iff.rfl⟩

theorem signTarget (s : Room) (live : Live s) :
    let F := linked sheet s.1.2
    contribution false F ≠ zeroJ ∧ direct F = zeroJ := by
  have eq : portion false (linked sheet s.1.2) = portion false (fly s.1.2) := by
    funext p q
    unfold portion
    rw [sheetAction]
    cases upper q <;> rfl
  constructor
  · change direct (portion false (linked sheet s.1.2)) ≠ zeroJ
    rw [eq]
    exact ((splitLive s live).1 false).1
  · have a : linked sheet (linked sheet s.1.2) site site = zeroJ := by
      obtain ⟨_,_,j,loc,_⟩ := live
      rw [loc,reversedHome]
    rw [sheetAction,show upper site = false from rfl,if_neg (by decide : ¬false = true)] at a
    change gainPair false (fly (linked sheet s.1.2) site site) = zeroJ
    rw [a]
    rfl

theorem forbiddenTarget (s : Room) (live : Live s) :
    ¬ Flight site (0,0) (linked sheet s.1.2) := by
  intro h
  have t := signTarget _ live
  exact t.1 ((shortRule _ (flightFixed h)).2.mp t.2)

theorem forbiddenEffect (s : Room) (live : Live s) (w : Word Fr gTwo gTwo)
    {x y : Room} (init : Live x) (go : Executes step w x y)
    (preserve : contribution false y.1.2 = contribution false (linked sheet s.1.2))
    (dark : direct y.1.2 = zeroJ) :
    ¬ charge w ⊆ keys := by
  intro budget
  have eq := paidFixed w budget go (fun _ => liveFlight _ init)
    (GridInterface.book_monotone w go _ init.1)
  exact (signTarget _ live).1 (preserve.symm.trans ((shortRule _ eq).2.mp dark))

end Seeker.MarkPhase
