import AncestryDecision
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
namespace Seeker.After


def nextPlace : V3 := ⟨0,1,0⟩
abbrev nextCtx : Ctx := ((1,1),twoModulators)
def check : Word Fr gTwo nextCtx :=
  .cons (.grid _ (.tick1 (0,0))) (.cons (.grid _ (.tick2 (1,0)))
    (.single (.grid _ (.mkPair (1,1) nextPlace true))))
def newKey : Rec gTwo := Sum.inl (TiedGrid.pairRec (1,1) nextPlace true)
def follows (C : NNReal) (s : St gTwo) := InClass C gTwo s ⟨nextCtx,check⟩
def screen (F : JField) :=
  gainPair true (tickSecond 1 (tickFirst 1 F) nextPlace nextPlace)

theorem screenValue (j : TwoWays.Joint2) :
    screen (TwoWaysGrid.onlyAtJ site site (gainPair false j)) =
      (⟨-(j.1.z+j.2.x),j.1.y+j.2.r,0,0⟩,⟨0,0,0,0⟩) := by
  apply Prod.ext <;> apply Num4.ext <;>
    simp [screen,nextPlace,site,gainPair,tickSecond,tickFirst,TwoWaysGrid.swapJ,
      MarkGrid.tickField,MarkGrid.behind,MarkGrid.ahead,TwoWaysGrid.onlyAtJ,
      MarkWorld.relay,V3.mk.injEq,zeroJ] <;> ring

theorem screenDark (j : TwoWays.Joint2) :
    screen (TwoWaysGrid.onlyAtJ site site (gainPair false j)) = zeroJ ↔ Seeker.Ancestry.opposite j := by
  rw [screenValue]
  simp [zeroJ,Seeker.Ancestry.opposite]
  omega

theorem price : charge check = {newKey} := by
  simp [charge,check,newKey,Word.single,keptByFragments,keptFrag,TiedGrid.kf,inlE]

theorem testRuns (s : St gTwo) :
    (∃ z, Executes step check s z) ↔ screen s.1.2 ≠ zeroJ := by
  constructor
  · rintro ⟨_,_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨go,_⟩,_⟩
    exact go
  · intro h
    exact ⟨_,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨h,rfl⟩,rfl⟩

theorem admission (C : NNReal) (s : St gTwo) :
    follows C s ↔ screen s.1.2 ≠ zeroJ := by
  constructor
  · exact fun h => (testRuns s).mp h.1
  · intro h
    refine ⟨(testRuns s).mpr h,?_⟩
    change calibration gTwo (charge check) ≤ C + 2
    rw [price]
    simp only [calibration,Finset.card_singleton,Nat.cast_one]
    exact le_trans (by norm_num : (1 : NNReal) ≤ 2) (le_add_of_nonneg_left zero_le)

def endState (m : Memory) (j : TwoWays.Joint2) :=
  ServingMotion.finish (act (writer site) (beforeWrite m j))

theorem diagnosis (C : NNReal) (m : Memory) (j : TwoWays.Joint2) :
    follows C (endState m j) ↔ ¬ Seeker.Ancestry.opposite (observed j) := by
  rw [admission]
  change screen (TwoWaysGrid.onlyAtJ site site (observed j)) ≠ zeroJ ↔ _
  have e : gainPair false (observed j) = observed j := by
    unfold observed
    rfl
  have k := screenDark (observed j)
  rw [e] at k
  exact not_congr k

end Seeker.After
