import TwoSitesBasis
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
namespace Seeker.FieldNetwork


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
set_option maxHeartbeats 6000000

/-- The phase of a receiver is a fixed property of its position. The two
unused parity patterns have no incoming connection in this realization. -/
def band (k : Fin 3) (q : V3) : Prop :=
  if k = 0 then q.x % 2 = q.y % 2 ∧ q.x % 2 = q.z % 2
  else if k = 1 then q.x % 2 ≠ q.y % 2 ∧ q.x % 2 = q.z % 2
  else q.x % 2 ≠ q.y % 2 ∧ q.y % 2 = q.z % 2

def layer (k : Fin 3) (F : JField) := ∀ p q, ¬ band k q → F p q = zeroJ

theorem neighborsBand (k : Fin 3) (q : V3) :
    (band (k-1) (MarkGrid.behind k q) ↔ band k q) ∧
    (band (k-1) (MarkGrid.ahead k q) ↔ band k q) := by
  fin_cases k
  · change (band 2 (MarkGrid.behind 0 q) ↔ band 0 q) ∧ (band 2 (MarkGrid.ahead 0 q) ↔ band 0 q)
    simp [band,MarkGrid.behind,MarkGrid.ahead]
    omega
  · change (band 0 (MarkGrid.behind 1 q) ↔ band 1 q) ∧ (band 0 (MarkGrid.ahead 1 q) ↔ band 1 q)
    simp [band,MarkGrid.behind,MarkGrid.ahead]
    omega
  · change (band 1 (MarkGrid.behind 2 q) ↔ band 2 q) ∧ (band 1 (MarkGrid.ahead 2 q) ↔ band 2 q)
    simp [band,MarkGrid.behind,MarkGrid.ahead]
    omega

theorem prevInjective (j k : Fin 3) (e : j-1 = k-1) : j = k := by
  fin_cases j <;> fin_cases k <;> revert e <;> decide

theorem onlyBand (j k : Fin 3) (q : V3) (a : band j q) (b : band k q) : j = k := by
  fin_cases j <;> fin_cases k <;> norm_num [band] at * <;> omega

def tick (L : LinksQ) (k : Fin 3) (F : JField) := tickSecondThrough k (L k) F
theorem carryLayer (L : LinksQ) (k : Fin 3) {F : JField} (h : layer (k-1) F) :
    layer k (tick L k F) := by
  intro p q n
  have u := h p (MarkGrid.behind k q) (fun e => n ((neighborsBand k q).1.mp e))
  have v := h p (MarkGrid.ahead k q) (fun e => n ((neighborsBand k q).2.mp e))
  have zero : relay ⟨0,0,0,0⟩ = ⟨0,0,0,0⟩ := rfl
  simp only [tick,tickSecondThrough,tickThrough,u,v,zeroJ,zero,APFSib.Links.iPow_zero_num]
  rfl

open Classical in
noncomputable def localStep (L : LinksQ) (F : JField) : JField := fun p q =>
  if band 0 q then tick L 0 F p q else
  if band 1 q then tick L 1 F p q else
  if band 2 q then tick L 2 F p q else zeroJ

theorem atBand (L : LinksQ) (F : JField) (p q : V3) (k : Fin 3) (h : band k q) :
    localStep L F p q = tick L k F p q := by
  unfold localStep
  split
  · rename_i e; rw [onlyBand 0 k q e h]
  split
  · rename_i e; rw [onlyBand 1 k q e h]
  split
  · rename_i e; rw [onlyBand 2 k q e h]
  rename_i a b c
  fin_cases k <;> contradiction

theorem noClock (L : LinksQ) (k : Fin 3) {F : JField} (h : layer (k-1) F) :
    localStep L F = tick L k F := by
  funext p q
  by_cases e : band k q
  · exact atBand L F p q k e
  rw [carryLayer L k h p q e]
  have off (j : Fin 3) (a : band j q) : tick L j F p q = zeroJ := by
    have n : ¬ band (k-1) (MarkGrid.behind j q) := fun b => e
      (by have t := onlyBand _ _ _ ((neighborsBand j q).1.mpr a) b
          have r : j = k := prevInjective j k t
          exact r ▸ a)
    have n' : ¬ band (k-1) (MarkGrid.ahead j q) := fun b => e
      (by have t := onlyBand _ _ _ ((neighborsBand j q).2.mpr a) b
          have r : j = k := prevInjective j k t
          exact r ▸ a)
    have zero : relay ⟨0,0,0,0⟩ = ⟨0,0,0,0⟩ := rfl
    simp only [tick,tickSecondThrough,tickThrough,h p _ n,h p _ n',zeroJ,zero,APFSib.Links.iPow_zero_num]
    rfl
  unfold localStep
  split
  · exact off _ (by assumption)
  split
  · exact off _ (by assumption)
  split
  · exact off _ (by assumption)
  · rfl

end Seeker.FieldNetwork
