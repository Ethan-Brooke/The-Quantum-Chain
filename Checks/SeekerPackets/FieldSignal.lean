import ControlNetwork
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
namespace Seeker.FieldGate


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

open WriterBoundary (addField)
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (lap)
open APFPaper6.TwoWaysGrid (the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order)

def sixAt (b : Bool) (F : JField) := if b then fly (fly F) else fly (lap F)
def h : Amp := (0,-4)

theorem cutProduct (b : Bool) (d e : Num4) :
    sixAt b (pairF (MarkGrid.onlyAt site d) (MarkGrid.onlyAt site e)) site site =
      if b then CornerScalar.joint h (TwoWays.pairOf d e) else zeroJ := by
  cases b
  · change fly (lap _) site site = zeroJ
    rw [lapOne,lapTwo]
    have z : round3 (MarkGrid.onlyAt site d) site = ⟨0,0,0,0⟩ := by rfl
    unfold pairF
    rw [z]
    exact (TwoWaysGrid.a_pair_with_nothing_held_by_one_way _).1
  · change fly (fly _) site site = CornerScalar.joint h _
    rw [lapTwo,lapTwo]
    change TwoWays.pairOf (MarkGrid.onlyAt site d site) (six (MarkGrid.onlyAt site e) site) = _
    rw [leftTransfer]
    apply Prod.ext <;> apply Num4.ext <;>
      simp [MarkGrid.onlyAt,h,CornerScalar.joint,CornerScalar.num,TwoWays.pairOf,TwoWays.cmul] <;> ring

theorem cutAdd (b : Bool) (F G : JField) :
    sixAt b (addField F G) = addField (sixAt b F) (sixAt b G) := by
  cases b <;> simp only [sixAt,if_true,Bool.false_eq_true,if_false,fly,lap,
    (tickAdd _ _ _).1,(tickAdd _ _ _).2]

theorem reading (b : Bool) (j : TwoWays.Joint2) :
    sixAt b (onlyAtJ site site j) site site =
      if b then CornerScalar.joint h j else zeroJ := by
  obtain ⟨d,e⟩ := j
  rw [splitAt,cutAdd]
  unfold addField north south
  rw [cutProduct,cutProduct]
  cases b <;> apply Prod.ext <;> apply Num4.ext <;>
    simp [h,CornerScalar.joint,CornerScalar.num,TwoWays.pairOf,TwoWays.cmul,TwoWays.jadd,nadd,zeroJ]

theorem writerAtSix (b : Bool) (s : St gTwo) (live : Live s) :
    gainPair false (sixAt b s.1.2 site site) ≠ zeroJ ↔ b = true := by
  obtain ⟨_,_,j,loc,form,nz⟩ := live
  rw [loc,reading]
  cases b
  · change gainPair false zeroJ ≠ zeroJ ↔ false = true
    simp [show gainPair false zeroJ = zeroJ from rfl]
  · change gainPair false (CornerScalar.joint h j) ≠ zeroJ ↔ true = true
    rw [CornerScalar.project,form]
    refine iff_of_true ?_ rfl
    intro eq
    simp [h,CornerScalar.joint,CornerScalar.num,TwoWays.cmul,zeroJ] at eq
    apply nz
    apply Prod.ext <;> apply Num4.ext <;> simp only [zeroJ] <;> omega

end Seeker.FieldGate
