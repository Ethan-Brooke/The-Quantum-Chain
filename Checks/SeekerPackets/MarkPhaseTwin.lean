import MarkPhaseFlight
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
namespace Seeker.MarkPhase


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

def twin {g : Ctx} (x : St g) : St g := ((x.1.1,mirror g.1 x.1.2),x.2)

theorem twinStart (b : Bool) (m : Memory) :
    twin (FirstPairRecord.start site b m) = FirstPairRecord.start site (!b) m := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  change M (onlyAtJ site site (FirstPairRecord.rawJoint b)) =
    onlyAtJ site site (FirstPairRecord.rawJoint (!b))
  funext p q
  rw [atZero]
  by_cases e : p = site ∧ q = site <;> cases b <;>
    simp only [onlyAtJ,reflectedSite,e,if_false] <;> rfl

theorem turnRight (a : Fin 3) (F : JField) :
    turnField (right a F) = right a (turnField F) := by
  funext p q
  fin_cases a <;> apply Prod.ext <;> apply Num4.ext <;>
    simp [turnField,turnJ,turnInPlace,uTurn,qmul,right,spin]

theorem turnTrans (F : JField) : turnField (transpose F) = transpose (turnField F) := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp [turnField,turnJ,turnInPlace,uTurn,qmul,transpose,swapJ]

theorem turnMirror (c : GCtx) (F : JField) :
    turnField (mirror c F) = mirror c (turnField F) := by
  unfold mirror left
  rw [CornerScalar.turn,turnTrans,turnRight,turnTrans,turnRight]

theorem oneKey (r : TiedGrid.Rc) (h : Sum.inl r ∈ keys) : r = pairKey site := by
  change Sum.inl r ∈ resource gTwo (pKeepTwo site).val at h
  rw [ServingMotion.original_records] at h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨k,hk,e⟩ := Finset.mem_map.mp h
    exact (Sum.inl_injective e).symm.trans (Finset.mem_singleton.mp hk)
  · obtain ⟨_,_,e⟩ := Finset.mem_map.mp h
    cases e

theorem atPair {b : MCtx} (x : St ((0,0),b)) :
    runs (.grid b (.mkPair (0,0) site false)) (twin x) ↔
    runs (.grid b (.mkPair (0,0) site false)) x := by
  change gainPair false (M x.1.2 site site) ≠ zeroJ ↔ gainPair false (x.1.2 site site) ≠ zeroJ
  rw [atWriterSite]

theorem pairSame {b : MCtx} (x : St ((0,0),b)) :
    act (.grid b (.mkPair (0,0) site false)) (twin x) =
      act (.grid b (.mkPair (0,0) site false)) x ∧
    act (.grid b (.mkPair (0,0) site false)) (twin x) =
      twin (act (.grid b (.mkPair (0,0) site false)) x) := by
  constructor <;> refine Prod.ext (Prod.ext rfl ?_) rfl
  · exact congrArg (onlyAtJ site site) (atWriterSite x.1.2)
  · exact (congrArg (onlyAtJ site site) (atWriterSite x.1.2)).trans (meetingFixed _).symm

theorem fragment {g h : Ctx} (f : Fr g h) (x : St g)
    (bill : keptFrag gTwo g h f ⊆ keys) :
    (runs f (twin x) ↔ runs f x) ∧ act f (twin x) = twin (act f x) := by
  cases f with
  | marks => exact ⟨Iff.rfl,rfl⟩
  | knockBoth => exact ⟨Iff.rfl,Prod.ext (Prod.ext rfl (turnMirror _ _)) rfl⟩
  | @grid c d b t =>
    cases t with
    | rd | rdPair => exact ⟨Iff.rfl,rfl⟩
    | tick1 => exact ⟨Iff.rfl,Prod.ext (Prod.ext rfl (throughFirst _ _)) rfl⟩
    | tick2 => exact ⟨Iff.rfl,Prod.ext (Prod.ext rfl (throughSecond _ _)) rfl⟩
    | mk way v s =>
      have token := oneKey _ (bill (Finset.mem_map.mpr ⟨_,Finset.mem_singleton_self _,rfl⟩))
      exact False.elim (Sum.inl_ne_inr token)
    | mkPair v s =>
      have token := oneKey _ (bill (Finset.mem_map.mpr ⟨_,Finset.mem_singleton_self _,rfl⟩))
      simp only [pairKey,TiedGrid.pairRec,Sum.inr.injEq,Prod.mk.injEq] at token
      obtain ⟨rfl,h1,h2,rfl⟩ := token
      have eq : c = (0,0) := Prod.ext h1 h2
      subst c
      exact ⟨atPair x,(pairSame x).2⟩

end Seeker.MarkPhase
