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


def product : TwoWays.Joint2 := TwoWays.pairOf ⟨1,0,0,1⟩ ⟨0,-2,-2,0⟩
def common (m : Memory) := entry m product
def pick (i j : Bool) : Fr gTwo gTwo :=
  if i = j then .grid _ (.mkPair (0,0) home i) else .grid _ (.mk (0,0) false home i)
def addr (i j : Bool) : TiedGrid.Rc :=
  if i = j then TiedGrid.pairRec (0,0) home i else TiedGrid.wayRec false (0,0) home i
def book (i j : Bool) := Function.update (fun _ => false) (addr i j) true
def withBook (b : TiedGrid.Rc → Bool) (m : Memory) (F : JField) : St gTwo := ((b,F),m)
def prepared (m : Memory) (i j : Bool) := withBook (book i j) m (pattern i j)

theorem ready (m : Memory) (i j : Bool) : runs (pick i j) (common m) := by
  cases i <;> cases j
  · change gainPair false product ≠ zeroJ
    decide
  · exact ⟨home,by change TwoWays.secondOpen false product
                   simp [TwoWays.secondOpen,MarkWorld.SideOpen,product,TwoWays.pairOf,TwoWays.cmul]⟩
  · exact ⟨home,by change TwoWays.secondOpen true product
                   simp [TwoWays.secondOpen,MarkWorld.SideOpen,product,TwoWays.pairOf,TwoWays.cmul]⟩
  · change gainPair true product ≠ zeroJ
    decide

theorem column (i : Bool) :
    TwoWaysGrid.madeSecondF home i (TwoWaysGrid.onlyAtJ home home product) =
      pattern i (!i) := by
  funext p q
  by_cases e : p = home <;> by_cases k : q = home
  · subst p; subst q
    cases i <;> rfl
  all_goals cases i <;> simp [TwoWaysGrid.madeSecondF,TwoWaysGrid.onlyAtJ,pattern,e,k,
    TwoWays.gainSecond,MarkWorld.partOn,zeroJ]

theorem prepare (m : Memory) (i j : Bool) :
    step gTwo gTwo (pick i j) (common m) (prepared m i j) := by
  refine ⟨ready _ _ _,?_⟩
  symm
  cases i <;> cases j
  · rfl
  · exact Prod.ext (Prod.ext rfl (column false)) rfl
  · exact Prod.ext (Prod.ext rfl (column true)) rfl
  · rfl

theorem priorRecord (m : Memory) (i j : Bool) :
    (prepared m i j).1.1 (addr i j) = true ∧
    (prepared m i j).1.1 (pairKey site) = false ∧
    (prepared m i j).1.2 = (start m i j).1.2 ∧
    (prepared m i j).2 = m := by
  have e : pairKey site ≠ addr i j := by cases i <;> cases j <;> decide
  refine ⟨?_,?_,rfl,rfl⟩ <;> simp [prepared,withBook,book,e]

theorem upstreamKnows (i j : Bool) :
    (∃ u, addr i j = TiedGrid.pairRec (0,0) home u) ↔ i = j := by
  by_cases h : i = j
  · exact iff_of_true ⟨i,by simp [addr,h]⟩ h
  · simp [addr,h,TiedGrid.wayRec,TiedGrid.pairRec]

theorem preparationBill (i j : Bool) :
    charge (Word.single (pick i j)) = {Sum.inl (addr i j)} := by
  cases i <;> cases j <;>
    simp [pick,addr,charge,Word.single,keptByFragments,keptFrag,TiedGrid.kf,inlE]

end Seeker.After
