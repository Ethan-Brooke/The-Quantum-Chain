import MarkPhaseFlight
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

def offPlane (F G : JField) := ∀ p q : V3, q.z ≠ 0 → F p q = G p q

theorem carryLeft (F G : JField) (e : offPlane F G) (k : Fin 3) :
    offPlane (tickFirst k F) (tickFirst k G) := by
  intro p q h
  simp only [tickFirst,MarkGrid.tickField,e _ q h]

theorem carryY (F G : JField) (e : offPlane F G) :
    offPlane (tickSecond 1 F) (tickSecond 1 G) := by
  intro p q h
  have a : (MarkGrid.behind 1 q).z ≠ 0 := h
  have b : (MarkGrid.ahead 1 q).z ≠ 0 := h
  simp only [tickSecond,MarkGrid.tickField,e _ _ a,e _ _ b]

theorem throughPlane (F G : JField) (e : offPlane F G) (p q : V3) (h : q.z = 0) :
    tickSecond 2 F p q = tickSecond 2 G p q := by
  have a : (MarkGrid.behind 2 q).z ≠ 0 := by change q.z - 1 ≠ 0; omega
  have b : (MarkGrid.ahead 2 q).z ≠ 0 := by change q.z + 1 ≠ 0; omega
  simp only [tickSecond,MarkGrid.tickField,e _ _ a,e _ _ b]

theorem sameArrival (F G : JField) (e : offPlane F G) :
    fly F site site = fly G site site := by
  have h := throughPlane _ _ (carryY _ _ e) site
  have a := h (MarkGrid.behind 0 site) rfl
  have b := h (MarkGrid.ahead 0 site) rfl
  let A := tickSecond 2 (tickSecond 1 F)
  let B := tickSecond 2 (tickSecond 1 G)
  change tickSecond 0 A site site = tickSecond 0 B site site
  change A site (MarkGrid.behind 0 site) = B site (MarkGrid.behind 0 site) at a
  change A site (MarkGrid.ahead 0 site) = B site (MarkGrid.ahead 0 site) at b
  simp only [tickSecond,MarkGrid.tickField,a,b]

theorem opposite (F : JField) (fixed : M F = F) :
    offPlane (M (portion true F)) (portion false F) := by
  intro p q h
  have e := congrFun (congrFun fixed p) q
  rw [atZero] at e ⊢
  by_cases k : 0 < q.z
  · have t : ¬ q.z < 0 := by omega
    simp [portion,upper,reflect,k,t,zeroJ]
  · have t : q.z < 0 := by omega
    simpa [portion,upper,reflect,k,t] using e

def answer (F : JField) := gainPair false (fly (lap F) site site)
def way (b : Bool) (F : JField) := answer (portion b F)

theorem sameWays (F : JField) (fixed : M F = F) :
    way true F = way false F := by
  have e := opposite F fixed
  have h : offPlane (lap (M (portion true F))) (lap (portion false F)) :=
    carryLeft _ _ (carryLeft _ _ (carryLeft _ _ e 1) 2) 0
  have a := sameArrival _ _ h
  rw [firstLap,secondLap] at a
  exact (atWriterSite _).symm.trans (congrArg (gainPair false) a)

theorem parts (F : JField) :
    answer F = TwoWays.jadd (way false F) (way true F) := by
  have split : F = addField (portion false F) (portion true F) := by
    funext p q
    cases h : upper q <;> simp [addField,portion,h,TwoWays.jadd,nadd,zeroJ]
  conv => lhs; rw [split]
  simp only [way,answer,fly,lap,(tickAdd _ _ _).1,(tickAdd _ _ _).2]
  rfl

theorem twiceZero (j : TwoWays.Joint2) : TwoWays.jadd j j = zeroJ ↔ j = zeroJ := by
  simp only [TwoWays.jadd,nadd,zeroJ,Prod.ext_iff,Num4.ext_iff]
  omega

theorem reinforced (F : JField) (fixed : M F = F) :
    way true F = way false F ∧ answer F = TwoWays.jadd (way true F) (way true F) ∧
    (answer F = zeroJ ↔ way true F = zeroJ) := by
  have e := sameWays _ fixed
  refine ⟨e,?_,?_⟩
  · rw [parts,e]
  · rw [parts,e,twiceZero]

end Seeker.MarkPhase
