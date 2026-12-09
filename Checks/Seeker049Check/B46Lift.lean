import B46Return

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

def short46 (j : Fin 8) : M46 :=
  match j.val with
  | 0 => (((1,0),(0,0)),((0,0),(1,0)))
  | 1 => (((0,-4),(0,0)),((2,2),(-2,-2)))
  | 2 => (((-8,-12),(-8,8)),((0,-12),(12,-4)))
  | 3 => (((-128,48),(96,32)),((0,48),(-144,-48)))
  | 4 => (((628,208),(-96,-352)),((128,-144),(420,432)))
  | 5 => (((-2208,-4672),(0,768)),((848,144),(-1584,-3824)))
  | 6 => (((-46432,6752),(-1088,576)),((256,-12576),(-33280,8096)))
  | _ => (((42240,306048),(92416,3328)),((-89216,-20480),(66048,124416)))

def normal46 (j : Fin 8) : M46 :=
  match j.val with
  | 0 => (((1,0),(0,0)),((0,0),(1,0)))
  | 1 => (((0,-2),(0,0)),((1,1),(-1,-1)))
  | 2 => (((-2,-3),(-2,2)),((0,-3),(3,-1)))
  | 3 => (((-8,3),(6,2)),((0,3),(-9,-3)))
  | 4 => (((157,52),(-24,-88)),((32,-36),(105,108)))
  | 5 => (((-138,-292),(0,48)),((53,9),(-99,-239)))
  | 6 => (((-1451,211),(-34,18)),((8,-393),(-1040,253)))
  | _ => (((330,2391),(722,26)),((-697,-160),(516,972)))

def content46 (j : Fin 8) : ℕ :=
  match j.val with
  | 0 => 2
  | 1 => 4
  | 2 => 5
  | 3 => 7
  | 4 => 5
  | 5 => 7
  | 6 => 8
  | _ => 10

theorem normalize46 : ∀ j : Fin 8,
    times46 (if j.val = 0 then 4 else 8) (short46 j) =
      times46 (2^(content46 j)) (normal46 j) ∧ reduce46 (normal46 j) = class46 j := by
  decide +kernel

theorem correction46 (x z : M46) :
    reduce46 (x + times46 32 z) = reduce46 x := by
  simp only [reduce46,mod46,times46,scale46,Prod.fst_add,Prod.snd_add]
  simp [Int.add_emod]

theorem fit46 (i : ℕ) (j : Fin 8) (s u p w : ℤ) (z : M46)
    (nonzero : s ≠ 0) (unit : p*u = 1+32*w)
    (lift : home46 i = times46 s (times46 u (normal46 j) + times46 32 z)) :
    covered46 i := by
  have nz : p ≠ 0 := by intro h; rw [h,zero_mul] at unit; omega
  refine ⟨j,s,p,normal46 j + times46 32 (times46 w (normal46 j) + times46 p z),
    nonzero,nz,?_,(correction46 _ _).trans (normalize46 j).2⟩
  rw [lift]
  have coord (a b : ℤ) :
      p*(s*(u*a+32*b)) = s*(a+32*(w*a+p*b)) := by
    linear_combination s*a*unit
  simp only [times46,scale46,Prod.fst_add,Prod.snd_add,coord]

end Seeker.Lift046
