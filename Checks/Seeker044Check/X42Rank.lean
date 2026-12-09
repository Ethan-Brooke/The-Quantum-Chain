import X42Orbit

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
namespace Seeker.Kernel042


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041

open APFPaper6.TwoWays (Joint2)
def mul42 (x y : Amp) : Amp := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)
def mat42 (i k : ℕ) : (Amp × Amp) × (Amp × Amp) :=
  let a := up42 i site
  let b := down42 i site
  let c := up42 k site
  let d := down42 k site
  ((mul42 (a.r,a.x) (d.y,d.z),mul42 (b.r,b.x) (c.y,c.z)),
   (mul42 (a.y,a.z) (d.r,d.x),mul42 (b.y,b.z) (c.r,c.x)))

def det42 (M : (Amp × Amp) × (Amp × Amp)) :=
  mul42 M.1.1 M.2.2 - mul42 M.1.2 M.2.1

theorem rows42 (i k : ℕ) (j : Joint2) :
    let M := mat42 i k
    upper39 (back42 i k j) = mul42 M.1.1 (upper39 j) + mul42 M.1.2 (lower39 j) ∧
    lower39 (back42 i k j) = mul42 M.2.1 (upper39 j) + mul42 M.2.2 (lower39 j) := by
  intro M
  constructor <;> apply Prod.ext <;>
    simp [M,mat42,upper39,lower39,back42,seed42,motion42,echo42,gainPair,num,opOn,cmul,nadd,mul42] <;> ring

theorem nonzero42 (x y : Amp) (a : x ≠ (0,0)) (b : mul42 x y = (0,0)) : y = (0,0) := by
  have p : x.1^2+x.2^2 ≠ 0 := by
    by_cases e : x.1 = 0
    · have r : x.2 ≠ 0 := fun f => a (Prod.ext e f)
      exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero r))
    · exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero e) (sq_nonneg _))
  have h : mul42 (x.1,-x.2) (mul42 x y) =
      ((x.1^2+x.2^2)*y.1,(x.1^2+x.2^2)*y.2) := by
    apply Prod.ext <;> simp [mul42] <;> ring
  rw [b] at h
  have h0 : ((x.1^2+x.2^2)*y.1,(x.1^2+x.2^2)*y.2) = ((0,0) : Amp) := h.symm.trans (by simp [mul42])
  simp [p] at h0
  exact Prod.ext h0.1 h0.2

theorem singular42 (i k : ℕ) (j : Joint2) (alive : live42 j)
    (dead : back42 i k j = zeroJ) : det42 (mat42 i k) = (0,0) := by
  let M := mat42 i k
  let u := upper39 j
  let v := lower39 j
  have r := rows42 i k j
  rw [dead] at r
  have e : mul42 M.1.1 u + mul42 M.1.2 v = (0,0) := r.1.symm
  have f : mul42 M.2.1 u + mul42 M.2.2 v = (0,0) := r.2.symm
  have adj (a b c d x y : Amp) :
      mul42 (mul42 a d - mul42 b c) x =
        mul42 d (mul42 a x + mul42 b y) - mul42 b (mul42 c x + mul42 d y) ∧
      mul42 (mul42 a d - mul42 b c) y =
        mul42 a (mul42 c x + mul42 d y) - mul42 c (mul42 a x + mul42 b y) := by
    constructor <;> apply Prod.ext <;> simp [mul42] <;> ring
  have t := adj M.1.1 M.1.2 M.2.1 M.2.2 u v
  rw [e,f] at t
  by_contra n
  have hu : upper39 j = (0,0) := nonzero42 (det42 M) u n
    (t.1.trans (by apply Prod.ext <;> simp [mul42]))
  have hv : lower39 j = (0,0) := nonzero42 (det42 M) v n
    (t.2.trans (by apply Prod.ext <;> simp [mul42]))
  apply alive.2
  rw [← alive.1]
  simp only [upper39,lower39,Prod.mk.injEq] at hu hv
  simp [seed42,gainPair,zeroJ,hu.1,hu.2,hv.1,hv.2]

end Seeker.Kernel042
