import R467Flight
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
namespace Seeker.RowBridge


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

theorem sameLedger (g : GCtx) {i j : Ctx} (v : Word Fr i j) :
    keptByFragments (Rec := Rec) keptFrag (g,twoModulators) v = charge v := by
  induction v with
  | nil => rfl
  | cons f t ih =>
    change keptFrag (g,twoModulators) _ _ f ∪ _ = keptFrag gTwo _ _ f ∪ charge t
    rw [← ih]
    have e : keptFrag (g,twoModulators) _ _ f = keptFrag gTwo _ _ f := by
      cases f <;> rfl
    rw [e]

/-- Any cut through the free second flight. The original unused suffix is the
test, paid on the same three keys. No observation is inserted at the cut. -/
theorem residual (C : NNReal) (hc : 1 ≤ C) (m : Memory)
    {g : GCtx} (w : Word Fr gTwo (g,twoModulators))
    (v : Word Fr (g,twoModulators) gTwo) (split : w.append v = motion) :
    let tail := v.append (writeServe site)
    charge w = ∅ ∧ charge tail = keys ∧
    ∃ y : Bool → StQ (g,twoModulators),
      (∀ a, Executes stepQO w (endpoint m a) (y a) ∧
        (InClassQO C (g,twoModulators) (y a) ⟨gTwo,tail⟩ ↔ a = false)) ∧
      memoryEq (y false) (y true) ∧
      APFB01.physicalClass (InClassQO C (g,twoModulators)) (y false) ≠
      APFB01.physicalClass (InClassQO C (g,twoModulators)) (y true) := by
  intro tail
  have empty : charge w ∪ charge v = ∅ := by rw [← charge_append,split,cost.1]
  have free : charge w = ∅ := Finset.eq_empty_of_forall_notMem
    (fun k hk => Finset.notMem_empty k (empty ▸ Finset.mem_union_left (charge v) hk))
  have whole : w.append tail = Coupling.trial := by
    unfold tail Coupling.trial
    rw [← Word.append_assoc,split]
  have paid : charge tail = keys := by
    have e := cost.2.1
    rw [← whole,charge_append,free,Finset.empty_union] at e
    exact e
  have first (a : Bool) : ∃ x, Executes stepQO w (endpoint m a) x := by
    have run : Executes stepQO (w.append v) (endpoint m a)
        (put relayLink (cutQ relayLink (released a m))) := by
      rw [split]
      exact motionRun _ _
    obtain ⟨x,r,_⟩ := (executes_append stepQO w v _ _).mp run
    exact ⟨x,r⟩
  choose y run using first
  have diff (a : Bool) : InClassQO C (g,twoModulators) (y a) ⟨gTwo,tail⟩ ↔ a = false := by
    constructor
    · rintro ⟨⟨z,go⟩,_⟩
      have e := (executes_append stepQO w tail _ _).mpr ⟨_,run a,go⟩
      rw [whole] at e
      exact (secondLive a m).mp (mustOpen (released a m) e)
    · intro e
      obtain ⟨⟨z,go⟩,_⟩ := (secondAdmission C hc a m).mpr e
      change Executes stepQO Coupling.trial (endpoint m a) z at go
      rw [← whole] at go
      obtain ⟨u,r,s⟩ := (executes_append stepQO w tail _ _).mp go
      have same := uniqueQ w r (run a)
      subst u
      refine ⟨⟨_,s⟩,?_⟩
      change calibration gTwo (keptByFragments (Rec := Rec) keptFrag (g,twoModulators) tail) ≤ cap C gTwo
      rw [sameLedger,paid]
      exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  refine ⟨free,paid,y,fun a => ⟨run a,diff a⟩,
    memoryRun w (carriedForward C hc m) (run false) (run true),?_⟩
  let accepts : APFB01.PhysicalState (InClassQO C (g,twoModulators)) → Prop := Quot.lift
    (fun x => InClassQO C (g,twoModulators) x ⟨gTwo,tail⟩) (fun _ _ h => congrFun h _)
  intro eq
  have yes : accepts (APFB01.physicalClass (InClassQO C (g,twoModulators)) (y false)) :=
    (diff false).mpr rfl
  rw [eq] at yes
  exact Bool.noConfusion ((diff true).mp yes)

end Seeker.RowBridge
