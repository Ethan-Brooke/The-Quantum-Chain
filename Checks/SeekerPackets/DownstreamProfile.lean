import DeriveResult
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
namespace Seeker.Downstream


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

def memoryEq {g : Ctx} (x y : StQ g) : Prop := x.1.1.1 = y.1.1.1 ∧ x.2 = y.2

theorem memoryStep {g h : Ctx} (f : Fr g h) {x y : StQ g} (same : memoryEq x y) :
    memoryEq (actQO f x) (actQO f y) := by
  rcases x with ⟨⟨⟨bx,X⟩,U,V⟩,mx⟩
  rcases y with ⟨⟨⟨byy,Y⟩,R,S⟩,myy⟩
  change bx = byy ∧ mx = myy at same
  obtain ⟨rfl,rfl⟩ := same
  cases f with
  | marks _ k => cases k <;> exact ⟨rfl,rfl⟩
  | knockBoth => exact ⟨rfl,rfl⟩
  | grid _ k => cases k <;> exact ⟨rfl,rfl⟩

theorem memoryRun {g h : Ctx} (w : Word Fr g h) {x y : StQ g} {u v : StQ h}
    (same : memoryEq x y) (a : Executes stepQO w x u) (b : Executes stepQO w y v) :
    memoryEq u v := by
  induction w with
  | nil => cases a; cases b; exact same
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,leftRun⟩ := a
    obtain ⟨_,⟨_,rfl⟩,rightRun⟩ := b
    exact ih (memoryStep f same) leftRun rightRun

theorem replay {g h : Ctx} (w : Word Fr g h) {x y : StQ g}
    (same : ∀ C, InClassQO C g x = InClassQO C g y)
    {u : StQ h} (a : Executes stepQO w x u) : ∃ v, Executes stepQO w y v := by
  let C := calibration g (resource g ⟨h,w⟩)
  have adm : InClassQO C g x ⟨h,w⟩ := ⟨⟨_,a⟩,le_add_of_nonneg_right zero_le⟩
  rw [same C] at adm
  exact adm.1

theorem afterCommon {g h : Ctx} (w : Word Fr g h) {x y : StQ g} {u v : StQ h}
    (same : ∀ C, InClassQO C g x = InClassQO C g y)
    (a : Executes stepQO w x u) (b : Executes stepQO w y v) (C : NNReal) :
    InClassQO C h u = InClassQO C h v := by
  funext ⟨d,t⟩
  have move {i j : StQ g} {s z : StQ h} (eq : ∀ B, InClassQO B g i = InClassQO B g j)
      (l : Executes stepQO w i s) (r : Executes stepQO w j z)
      (ok : InClassQO C h s ⟨d,t⟩) : InClassQO C h z ⟨d,t⟩ := by
    obtain ⟨⟨e,tail⟩,cost⟩ := ok
    obtain ⟨f,ran⟩ := replay (w.append t) eq
      ((executes_append stepQO w t i e).mpr ⟨s,l,tail⟩)
    obtain ⟨z',earlierRun,suffix⟩ := (executes_append stepQO w t j f).mp ran
    obtain rfl := uniqueQ w r earlierRun
    exact ⟨⟨_,suffix⟩,cost⟩
  exact propext ⟨move same a b,move (fun B => (same B).symm) b a⟩

theorem downstreamNeedsTurn {h : Ctx} (w : Word Fr gTwo h) (U V : LinksQ) (m : Memory)
    {u v : StQ h} (a : Executes stepQO w (loadAt U V false m) u)
    (b : Executes stepQO w (loadAt U V true m) v)
    (C : NNReal) {A : Type*} (test : APFB01.PhysicalState (InClassQO C h) → A)
    (diff : test (APFB01.physicalClass (InClassQO C h) u) ≠
      test (APFB01.physicalClass (InClassQO C h) v)) : OddLoop U ∨ OddLoop V := by
  by_contra n
  have eq := afterCommon w (fun B => allProfiles B U V m
    (fun t => n (.inl t)) (fun t => n (.inr t))) a b C
  exact diff (congrArg test (Quot.sound eq))

end Seeker.Downstream
