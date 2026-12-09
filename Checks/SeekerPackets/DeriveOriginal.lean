import DeriveFlat
import Definitions.Def_APFOne_TheSourceDataAndDeclaredFormsOfTheQuarterTurnOneWorld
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
namespace Seeker.Derivation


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

theorem flatPath {p : V3} {n : Count} (walk : Seeker.Coupling.Path flat p n) : n = 0 := by
  induction walk with
  | origin => rfl
  | forward _ _ ih => rw [ih]; rfl
  | backward _ _ ih => rw [ih]; rfl

theorem noTurn : ¬ OddLoop flat := by
  rintro (h|h)
  · exact (by decide : (1 : Count) ≠ 0) (flatPath h)
  · exact (by decide : (3 : Count) ≠ 0) (flatPath h)

theorem originalRun (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (a : Bool) (m : Memory) :
    Executes step trial (start site a m) (flatFinish m) ∧
    InClass C gTwo (start site a m) sameWord.val ∧
    (flatCut a m).1.1 (pairKey site) = false ∧
    (flatWrite m).1.1 (pairKey site) = true ∧
    WriterBoundary.ServesAt C hr (flatCut a m) (flatWrite m) ∧
    satisfies C hr (flatFinish m) ∧
    cls C (flatFinish m) = cls C (ServingMotion.finish (target site m)) := by
  obtain ⟨go,admit,srv,met,finish⟩ := flatService C hc hr a m
  obtain ⟨y,eq,ran⟩ :=
    (Quarter.at_even_links_a_word_of_the_quarter_turn_one_world_runs_as_in_the_one_world
      trial (start site a m) (Quarter.evenQO (flatFinish m))).mp go
  have hit : flatFinish m = y := congrArg Quarter.forgetQ eq
  subst y
  refine ⟨ran,(Quarter.at_even_links_what_can_follow_in_the_quarter_turn_one_world_is_the_one_worlds
    C gTwo (start site a m) sameWord.val).mp admit,rfl,?_,srv,met,finish⟩
  change decide (pairKey site = pairKey site) = true
  exact decide_eq_true rfl

theorem noPrepSwitch {g : Ctx} (w : Word Fr g gTwo) {x y : StQ g} {u v : StQ gTwo}
    (same : x.1 = y.1) (a : Executes stepQO w x u) (b : Executes stepQO w y v)
    (m n : Memory) :
    ¬ (u = loadAt flat flat false m ∧ v = loadAt flat flat true n) := by
  rintro ⟨rfl,rfl⟩
  have e := linkIndependence w same a b
  have val := congrArg (fun z : Quarter.SQ => z.1.2 site site) e
  change source false site site = source true site site at val
  simp only [Coupling.source,onlyAtJ, and_self, if_true] at val
  exact FirstPairRecord.distinct_products val

end Seeker.Derivation
