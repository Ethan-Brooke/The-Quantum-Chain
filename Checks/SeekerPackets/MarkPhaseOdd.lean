import MarkPhaseReplay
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

def OddField (c : GCtx) (F : JField) :=
  mirror c F = CornerScalar.field (-1,0) F

theorem oddDark (F : JField) (o : OddField (0,0) F) :
    gainPair false (F site site) = zeroJ := by
  have h := atWriterSite F
  change M F = CornerScalar.field (-1,0) F at o
  rw [o] at h
  change gainPair false (CornerScalar.joint (-1,0) (F site site)) = _ at h
  rw [CornerScalar.project] at h
  generalize gainPair false (F site site) = j at *
  simp only [CornerScalar.joint,CornerScalar.num,TwoWays.cmul,Prod.ext_iff,Num4.ext_iff] at h
  apply Prod.ext <;> apply Num4.ext <;> simp only [zeroJ] <;> omega

theorem oddStep {g h : Ctx} (f : Fr g h) (x : St g)
    (bill : keptFrag gTwo g h f ⊆ keys) (ok : runs f x)
    (o : OddField g.1 x.1.2) :
    OddField h.1 (act f x).1.2 := by
  cases f with
  | marks => exact o
  | knockBoth =>
    change OddField _ (turnField x.1.2)
    unfold OddField at o ⊢
    rw [← turnMirror,o,CornerScalar.turn]
  | @grid c d b t =>
    change OddField c x.1.2 at o
    cases t with
    | rd | rdPair => exact o
    | tick1 =>
      change OddField (c.1+1,c.2) (tickFirst (c.1+1) x.1.2)
      unfold OddField at o ⊢
      rw [← throughFirst,o,(CornerScalar.tick _ _ _).1]
    | tick2 =>
      change OddField (c.1,c.2+1) (tickSecond (c.2+1) x.1.2)
      unfold OddField at o ⊢
      rw [← throughSecond,o,(CornerScalar.tick _ _ _).2]
    | mk way v s =>
      have token := oneKey _ (bill (Finset.mem_map.mpr ⟨_,Finset.mem_singleton_self _,rfl⟩))
      exact False.elim (Sum.inl_ne_inr token)
    | mkPair v s =>
      have token := oneKey _ (bill (Finset.mem_map.mpr ⟨_,Finset.mem_singleton_self _,rfl⟩))
      simp only [pairKey,TiedGrid.pairRec,Sum.inr.injEq,Prod.mk.injEq] at token
      obtain ⟨rfl,h1,h2,rfl⟩ := token
      have eq : c = (0,0) := Prod.ext h1 h2
      subst c
      exact False.elim (ok (oddDark _ o))

theorem staysOdd {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (budget : charge w ⊆ keys) (go : Executes step w x y)
    (o : OddField g.1 x.1.2) : OddField h.1 y.1.2 := by
  induction w with
  | nil => cases go; exact o
  | cons f w ih =>
    obtain ⟨_,⟨ok,rfl⟩,rest⟩ := go
    exact ih (Finset.Subset.trans Finset.subset_union_right budget) rest
      (oddStep f _ (Finset.Subset.trans Finset.subset_union_left budget) ok o)

theorem noRecovery (w : Word Fr gTwo gTwo) {x y : Room}
    (budget : charge w ⊆ keys) (go : Executes step w x y)
    (o : OddField (0,0) x.1.2) : ¬ runs (writer site) y :=
  fun ok => ok (oddDark _ (staysOdd w budget go o))

end Seeker.MarkPhase
