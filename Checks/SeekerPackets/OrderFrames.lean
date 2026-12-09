import OrderWeave
import OrderForced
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
namespace Seeker.Order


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

open APFSib.E4AsWritten (TurnsSome)
def Frames (s : Room) : ℕ → Bits
  | 0 => (R s).2
  | 1 => (R (staged s)).2
  | 2 => (R (refresh (staged s))).2
  | 3 => (R (refresh (refresh (staged s)))).2
  | _ => (R (hand s)).2

theorem snapshots (s : Room) (i : ℕ) (le : i ≤ 4) :
    Frames s i = markers (R s) i := by
  have a : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases a with rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact congrArg Prod.snd (firstChange s).2.1
  · rw [Frames,(update _).2,(firstChange _).2.1]; rfl
  · rw [Frames,(update _).2,(update _).2,(firstChange _).2.1]; rfl
  · exact congrArg Prod.snd (completed s).2

def Forced (s : Room) : Prop :=
  runOf (R s) (Frames s) 4 ∧
  (∀ i, i < 4 → ∀ y, TurnsSome (!signal s) (Frames s i) y → y = Frames s (i+1)) ∧
  ∀ y, ¬TurnsSome (!signal s) (Frames s 4) y

theorem nativeOrder (s : Room) (h : held (R s)) : Forced s := by
  obtain ⟨a,b,_⟩ := allStages _ h
  refine ⟨⟨rfl,?_⟩,?_,?_⟩
  · intro i e
    rw [snapshots s i (by omega),snapshots s (i+1) (by omega)]
    exact a.2 i e
  · intro i e y
    rw [snapshots s i (by omega),snapshots s (i+1) (by omega)]
    exact fun ok => (b i (by omega) y ok).2
  · intro y
    rw [snapshots s 4 le_rfl]
    exact fun ok => Nat.lt_irrefl _ (b 4 le_rfl y ok).1

theorem firstContact (s : Room) (h : held (R s)) :
    Forced s ∧ (∀ q, Executes step (beginRead q) s (staged s) ↔ q = signal s) ∧
    (∀ b, step gTwo (nextCtx gTwo b) (tick gTwo b) (staged s) (act (tick gTwo b) (staged s))) := by
  refine ⟨nativeOrder s h,?_,fun b => ⟨always _ _,rfl⟩⟩
  intro q
  rw [readRun,(actualRead _ h).2.1]

theorem oneBlock (s : Room) (h : held (R s)) (b : Bool) (F : JField) :
    Executes step (segment (signal s) b) (shiftGrid s F)
      (shiftGrid (hand s) (fieldStep b F)) := by
  have hs : held (R (shiftGrid s F)) := h
  have head := ((firstContact (shiftGrid s F) hs).2.1 (signal s)).mpr rfl
  exact (executes_append step _ _ _ _).mpr ⟨_,head,timed s b F⟩

end Seeker.Order
