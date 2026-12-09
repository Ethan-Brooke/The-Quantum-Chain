import A45Family
import CoreAdaptive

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
namespace Seeker.Reuse045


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042 Seeker.Spectrum043 Seeker.Split044

open Seeker.CoreTest (Block Pick Snapshot follows see chain underlying)

theorem track45 (k : Pick) (ws vs : List Block) {past : List Snapshot} {x y z t : StQ gTwo}
    (mem : memoryEq x y) (a : follows k past x ws z) (b : follows k past y vs t)
    (len : ws.length = vs.length) : ws = vs ∧ memoryEq z t := by
  induction ws generalizing past x y vs with
  | nil =>
    cases vs with
    | nil =>
      change z = x at a
      change t = y at b
      subst z; subst t; exact ⟨rfl,mem⟩
    | cons => simp at len
  | cons w ws ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      obtain ⟨eq,u,go,f⟩ := a
      obtain ⟨eq',u',go',f'⟩ := b
      have e : see x = see y := Prod.ext mem.1 mem.2
      rw [e] at eq f
      have head := eq.trans eq'.symm
      rw [← head] at go'
      have rest := ih vs (memoryRun w mem go go') f f' (Nat.succ.inj len)
      exact ⟨by rw [rest.1,head],rest.2⟩

theorem reproduce45 (k : Pick) (ws : List Block) {past : List Snapshot} {x y z t : StQ gTwo}
    (mem : memoryEq x y) (a : follows k past x ws z) (run : Executes stepQO (CoreTest.chain ws) y t) :
    follows k past y ws t := by
  induction ws generalizing past x y z with
  | nil => exact Eq.symm run
  | cons w ws ih =>
    obtain ⟨eq,u,go,f⟩ := a
    obtain ⟨v,go',rest⟩ := (executes_append stepQO w (CoreTest.chain ws) _ _).mp run
    have e : see x = see y := Prod.ext mem.1 mem.2
    rw [e] at eq f
    exact ⟨eq,v,go',ih (memoryRun w mem go go') f rest⟩

def passes45 (C : NNReal) (k : Pick) (past : List Snapshot) (ws : List Block) (x : StQ gTwo) :=
  (∃ z, follows k past x ws z) ∧ InClassQO C gTwo x ⟨gTwo,CoreTest.chain ws⟩

def adaptive45 (C : NNReal) (x y : StQ gTwo) :=
  ∃ k past ws, charge (CoreTest.chain ws) ⊆ keys ∧ passes45 C k past ws x ∧ ¬ passes45 C k past ws y

theorem flatten45 (C : NNReal) (x y : StQ gTwo) (mem : memoryEq x y)
    (h : adaptive45 C x y) : separates42 C x y := by
  obtain ⟨k,past,ws,bill,⟨⟨z,go⟩,yes⟩,no⟩ := h
  refine ⟨gTwo,CoreTest.chain ws,bill,yes,?_⟩
  intro adm
  obtain ⟨t,r⟩ := adm.1
  exact no ⟨⟨t,reproduce45 k ws mem go r⟩,adm⟩

theorem constant45 (C : NNReal) (hr : Respects C) (hq : RespectsQ C) (s t : Room)
    (h : serviced42 C hr hq s t) : adaptive45 C (seat T s) (seat T t) := by
  obtain ⟨u,_,_,bill,_,_,_,_,_,_,yes,no⟩ := h
  let w := u.append (writeServe site)
  have e : CoreTest.chain [w] = w := Word.append_nil w
  refine ⟨fun _ => w,[],[w],?_,⟨?_,?_⟩,?_⟩
  · rw [e]; unfold w; rw [bill]
  · obtain ⟨z,go⟩ := yes.1
    exact ⟨z,rfl,z,go,rfl⟩
  · rw [e]; exact yes
  · intro h'
    have a := h'.2
    rw [e] at a
    exact no a

end Seeker.Reuse045
