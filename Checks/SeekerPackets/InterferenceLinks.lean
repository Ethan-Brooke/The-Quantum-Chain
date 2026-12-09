import InterferenceSplit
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

def sheet : Links := fun k p => if k = 0 then upper p else false
def plain : Links := fun _ _ => false
def linked (L : Links) (F : JField) :=
  tickSecondS 0 L (tickSecondS 2 L (tickSecondS 1 L F))

theorem unchanged (F : JField) : linked plain F = fly F := rfl

theorem sheetAction (F : JField) (p q : V3) :
    linked sheet F p q = if upper q then negJ (fly F p q) else fly F p q := by
  have e : sheet 0 (MarkGrid.behind 0 q) = upper q := rfl
  have d : sheet 0 q = upper q := rfl
  let G := tickSecond 2 (tickSecond 1 F)
  change tickSecondS 0 sheet G p q = if upper q then negJ (tickSecond 0 G p q) else tickSecond 0 G p q
  cases h : upper q <;>
    simp only [tickSecondS,tickFieldS,e,d,h,sg,Bool.false_eq_true,if_false,if_true,
      tickSecond,MarkGrid.tickField,assemble,negJ,negN,MarkWorld.relay]
  apply Prod.ext <;> apply Num4.ext <;> simp <;> ring

theorem signSplit (F : JField) :
    addField (linked sheet F) (portion true (fly F)) = portion false (fly F) := by
  funext p q
  unfold addField
  rw [sheetAction]
  cases e : upper q <;> simp [portion,e,TwoWays.jadd,nadd,negJ,negN,zeroJ]

theorem signResult (F : JField) (p q : V3) (eq : upper q = false) :
    TwoWays.jadd (linked sheet (linked sheet F) p q) (returned true F p q) =
      returned false F p q := by
  have sum (A B : JField) : fly (addField A B) = addField (fly A) (fly B) := by
    simp only [fly,(tickAdd _ _ _).2]
  have e := congrArg fly (signSplit F)
  rw [sum] at e
  rw [sheetAction,eq,if_neg (by decide : ¬false = true)]
  exact congrFun (congrFun e p) q

theorem reversedHome (j : TwoWays.Joint2) :
    linked sheet (linked sheet (onlyAtJ site site j)) site site = zeroJ := by
  have h := signResult (onlyAtJ site site j) site site rfl
  rw [homeTerms,homeTerms] at h
  generalize linked sheet (linked sheet (onlyAtJ site site j)) site site = z at *
  generalize CornerScalar.joint (0,-2) j = y at h
  simp only [TwoWays.jadd,nadd,Prod.ext_iff,Num4.ext_iff] at h
  apply Prod.ext <;> apply Num4.ext <;> simp only [zeroJ] <;> omega

theorem bothLinked (s : Quarter.StQ gTwo) (b : Bool) :
    Quarter.stepQO gTwo (nextCtx gTwo b) (tick gTwo b) s (Quarter.actQO (tick gTwo b) s) := by
  cases b <;> exact ⟨trivial,rfl⟩

end Seeker.Interference
