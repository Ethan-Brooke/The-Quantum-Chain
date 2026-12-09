import Y43Vertical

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
namespace Seeker.Split044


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042 Seeker.Spectrum043

open APFPaper6.TwoWays (Joint2 pairOf)
def bright44 (v : Num4) := v.r ≠ v.z ∨ v.x ≠ -v.y
def cone44 (F : Field) (n : ℕ) :=
  (∀ p, (n:ℤ) < height p → F p = blank43) ∧
  ∃ p, height p = n ∧ bright44 (F p)

theorem excite44 (v : Num4) (h : bright44 v) (k : ZMod 4) :
    (iPow k (relay v)).r ≠ 0 ∨ (iPow k (relay v)).x ≠ 0 := by
  have e (n : ℕ) : (iTurn^[n] (relay v)).r ≠ 0 ∨ (iTurn^[n] (relay v)).x ≠ 0 := by
    induction n with
    | zero =>
      simp only [Function.iterate_zero_apply,relay]
      unfold bright44 at h
      omega
    | succ n ih =>
      rw [Function.iterate_succ_apply',iTurn_apply]
      simp only
      omega
  exact e k.val

theorem move44 (F : Field) (n : ℕ) (k : Fin 3) (h : cone44 F n) :
    cone44 (hop T k F) (n+1) := by
  obtain ⟨bound,p,hp,lit⟩ := h
  constructor
  · intro q hq
    apply voidHop43 <;> apply bound
    · rw [(neighbors _ _).1]; omega
    · rw [(neighbors _ _).2]; omega
  · let q := MarkGrid.ahead k p
    have hq : height q = (n:ℤ)+1 := (neighbors p k).2.trans (by rw [hp])
    have a : MarkGrid.behind k q = p := by
      unfold q
      fin_cases k <;> simp [MarkGrid.behind,MarkGrid.ahead]
    have b := bound (MarkGrid.ahead k q) (by rw [(neighbors _ _).2,hq]; omega)
    have e : relay blank43 = blank43 := rfl
    have z (t : ZMod 4) : iPow t blank43 = blank43 :=
      Function.iterate_fixed (show iTurn blank43 = blank43 by rfl) t.val
    refine ⟨q,by omega,?_⟩
    unfold hop tickThrough
    rw [a,b,e,z]
    exact excite44 _ lit _

theorem frontier44 (v : Num4) (h : bright44 v) (n : ℕ) :
    cone44 (fly42 (MarkGrid.onlyAt site v) n) n := by
  induction n with
  | zero =>
    refine ⟨?_,site,rfl,?_⟩
    · intro q hq
      have nq : q ≠ site := by intro eq; subst q; exact lt_irrefl (0:ℤ) hq
      simp [fly42,MarkGrid.onlyAt,nq,blank43]
    · simpa [fly42,MarkGrid.onlyAt] using h
  | succ n ih => exact move44 _ _ _ ih

end Seeker.Split044
