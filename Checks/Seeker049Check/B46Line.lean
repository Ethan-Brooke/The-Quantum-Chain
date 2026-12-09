import B46Whole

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
open Seeker.Derivation
open Seeker.Downstream APFClosedWorld.Occupant
open Seeker.RowBridge
open Seeker.FieldNetwork
open Seeker.Arrival
open Seeker.Reuse
open Seeker.Cost
open Seeker.LinkedScale
namespace Seeker.Lift046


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

open APFOne.Quarter (DistQ DeltaQ renameQ forgetQ RespectsQ)
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000

open APFSib.Links (iPow iTurn trueFrom iTurn_apply)
open APFPaper6.MarkWorld (relay)
open APFPaper6.TwoWays (opOn cmul)
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000

open APFSib.Links (tickFirstThrough)
open APFOne.CornerScalar (num joint field state)

set_option maxHeartbeats 8200000
set_option maxRecDepth 64000

open Seeker.CommonFlight

open Seeker.SourceReach

open APFBridge
open APFOne.FirstPairRecord (rawJoint)
open PairedRead (roomOf kept observe)
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042 Seeker.Spectrum043 Seeker.Split044 Seeker.Reuse045

open APFPaper6.TwoWays (Joint2)

def wedge46 (x y : Joint2) :=
  mul42 (upper39 x) (lower39 y) - mul42 (lower39 x) (upper39 y)

theorem transfer46 (i k : ℕ) (x y : Joint2) :
    wedge46 (back42 i k x) (back42 i k y) =
      mul42 (det42 (mat42 i k)) (wedge46 x y) := by
  have r := rows42 i k x
  have s := rows42 i k y
  unfold wedge46
  rw [r.1,r.2,s.1,s.2]
  generalize mat42 i k = M
  generalize upper39 x = a
  generalize lower39 x = b
  generalize upper39 y = c
  generalize lower39 y = d
  apply Prod.ext <;> simp [det42,mul42] <;> ring

theorem fullLoss46 (i k : ℕ) (x y : Joint2) (h : det42 (mat42 i k) = (0,0)) :
    wedge46 (back42 i k x) (back42 i k y) = (0,0) := by
  rw [transfer46,h]
  simp [mul42]

theorem pairEq46 (x y : Joint2) (a : live42 x) (b : live42 y) (u v : Amp)
    (f : mul42 u (upper39 x) = mul42 v (upper39 y))
    (g : mul42 u (lower39 x) = mul42 v (lower39 y)) :
    joint u x = joint v y := by
  rw [← a.1,← b.1]
  simp only [mul42,upper39,lower39,Prod.mk.injEq] at f g
  apply Prod.ext <;> apply Num4.ext <;>
    simp [joint,num,cmul,seed42,gainPair,f.1,f.2,g.1,g.2]

theorem active46 {x : Joint2} (a : live42 x) (e : upper39 x = (0,0)) :
    lower39 x ≠ (0,0) := by
  intro f
  apply a.2
  rw [← a.1]
  simp only [upper39,lower39,Prod.mk.injEq] at e f
  simp [seed42,gainPair,zeroJ,e.1,e.2,f.1,f.2]

theorem common46 (x y : Joint2) (a : live42 x) (b : live42 y) (h : wedge46 x y = (0,0)) :
    ∃ u v : Amp, u ≠ (0,0) ∧ v ≠ (0,0) ∧ joint u x = joint v y := by
  have e : mul42 (upper39 x) (lower39 y) = mul42 (lower39 x) (upper39 y) :=
    sub_eq_zero.mp h
  have comm (r s : Amp) : mul42 r s = mul42 s r := by
    apply Prod.ext <;> simp [mul42] <;> ring
  by_cases f : upper39 x = (0,0)
  · have g : upper39 y = (0,0) := nonzero42 _ _ (active46 a f)
      (e.symm.trans (by rw [f]; simp [mul42]))
    refine ⟨lower39 y,lower39 x,active46 b g,active46 a f,pairEq46 x y a b _ _ ?_ (comm _ _)⟩
    simp [f,g,mul42]
  · have g : upper39 y ≠ (0,0) := by
      intro t
      exact active46 b t (nonzero42 _ _ f (e.trans (by rw [t]; simp [mul42])))
    exact ⟨upper39 y,upper39 x,g,f,pairEq46 x y a b _ _ (comm _ _) ((comm _ _).trans e.symm)⟩

end Seeker.Lift046
