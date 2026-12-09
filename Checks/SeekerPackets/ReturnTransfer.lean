import AfterNamed
import AfterMinimum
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
namespace Seeker.Return


open WriterBoundary (addField)
def north := MarkGrid.onlyAt site ⟨1,0,0,0⟩
def south := MarkGrid.onlyAt site ⟨0,0,1,0⟩
def k : Amp := (0,-16)

set_option maxHeartbeats 10000000 in
theorem basis :
    six north site = ⟨0,-4,0,0⟩ ∧ six south site = ⟨0,0,0,-4⟩ ∧
    six (six north) site = ⟨4,0,0,0⟩ ∧ six (six south) site = ⟨0,0,4,0⟩ :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem expandAt (d : Num4) : MarkGrid.onlyAt site d = mix d north south := by
  funext p
  by_cases e : p = site <;> apply Num4.ext <;>
    simp [mix,north,south,MarkGrid.onlyAt,e,TwoWays.opOn,TwoWays.cmul,nadd]

theorem leftTransfer (d : Num4) :
    six (MarkGrid.onlyAt site d) site = TwoWays.cmul 0 (-4) d := by
  rw [expandAt,mixSix]
  unfold mix
  rw [basis.1,basis.2.1]
  apply Num4.ext <;> simp [TwoWays.opOn,TwoWays.cmul,nadd] <;> ring

theorem rightTransfer (d : Num4) :
    six (six (MarkGrid.onlyAt site d)) site = TwoWays.cmul 4 0 d := by
  rw [expandAt,mixSix,mixSix]
  unfold mix
  rw [basis.2.2.1,basis.2.2.2]
  apply Num4.ext <;> simp [TwoWays.opOn,TwoWays.cmul,nadd] <;> ring

theorem transferProduct (f g : Num4) :
    arrival (pairF (MarkGrid.onlyAt site f) (MarkGrid.onlyAt site g)) site site =
      CornerScalar.joint k (TwoWays.pairOf f g) := by
  unfold arrival
  change LoadedInlet.fly (TicksBeforePair.lap (earlier _)) site site = _
  unfold earlier
  rw [lapOne,lapTwo,lapTwo,lapTwo,lapOne,lapTwo]
  change TwoWays.pairOf (six (MarkGrid.onlyAt site f) site)
    (six (six (MarkGrid.onlyAt site g)) site) = _
  rw [leftTransfer,rightTransfer]
  apply Prod.ext <;> apply Num4.ext <;>
    simp [k,CornerScalar.joint,CornerScalar.num,TwoWays.pairOf,TwoWays.cmul] <;> ring

theorem splitAt (d e : Num4) : onlyAtJ site site (d,e) =
    addField (pairF north (MarkGrid.onlyAt site d)) (pairF south (MarkGrid.onlyAt site e)) := by
  funext p q
  by_cases a : p = site <;> by_cases b : q = site <;>
    apply Prod.ext <;> apply Num4.ext <;>
    simp [addField,onlyAtJ,north,south,pairF,MarkGrid.onlyAt,a,b,TwoWays.pairOf,TwoWays.cmul,
      TwoWays.jadd,nadd,zeroJ]

theorem transfer (j : TwoWays.Joint2) :
    arrival (onlyAtJ site site j) site site = CornerScalar.joint k j := by
  obtain ⟨d,e⟩ := j
  rw [splitAt,flightAdd]
  unfold addField north south
  rw [transferProduct,transferProduct]
  apply Prod.ext <;> apply Num4.ext <;>
    simp [k,CornerScalar.joint,CornerScalar.num,TwoWays.pairOf,TwoWays.cmul,TwoWays.jadd,nadd]

end Seeker.Return
