/-
APF Foundation Ledger — private research, Seeker 211
name: APFSeeker_each_repetition_reaches_the_two_mixtures_in_the_original_three_key_service
title: Original service with any finite number of exchanged and recaptured blocks, full task and both future conditions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–210. Original APFOne fragment semantics.
statement: Original service with any finite number of exchanged and recaptured blocks, full task and both future conditions. Scope is the specified field readings in the original supplied world and the priced native words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_writer_recaptures_the_return_after_any_number_of_blocks
import Theorems.Thm_APFSeeker_the_two_native_mixtures_have_the_same_phase_and_equal_strength_as_the_mirror_numerator
import Theorems.Thm_APFSeeker_the_unfiltered_remote_cell_alone_accounts_for_the_full_home_reading
import Definitions.Def_APFSeeker_TheNativeFourthTickCutAndTheTwoPaidHomeTests

set_option autoImplicit false
namespace Seeker.Relay211
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madePairF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.CornerScalar (field joint num)
open APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Orbit101 (room101 laps101 lapRun101 lapCharge101)
open Seeker.Trial150 (launch Complete)
open Seeker.Return (satisfies)
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
noncomputable section

theorem cut (x : Room) :
    outbound = firstFour.append nextTwo ∧
    Executes step firstFour x (middle x) ∧ Executes step nextTwo (middle x) (room101 2 x) ∧
    charge firstFour = ∅ ∧ charge nextTwo = ∅ := by
  refine ⟨rfl,⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,?_,?_⟩
  · change (∅ : Finset (Rec gTwo)) ∪ (∅ ∪ (∅ ∪ (∅ ∪ ∅))) = ∅
    simp
  · change (∅ : Finset (Rec gTwo)) ∪ (∅ ∪ ∅) = ∅
    simp

theorem extend (C : NNReal) (hr : Respects C) (b : Bool)
    (w u : Word Fr gTwo gTwo) (x y : Room) (h : Complete C hr b w x)
    (a : Executes step u x y) (pay : charge u ⊆ keys) (ok : satisfies C hr y) :
    Complete C hr b (w.append u) y := by
  have eq : charge (w.append u) = keys := by
    rw [charge_append,h.2.2.2.1,Finset.union_eq_left.mpr pay]
  have e := (executes_append step w u (launch b) y).mpr ⟨x,h.1,a⟩
  refine ⟨e,?_,ok,eq,?_,?_⟩
  · exact (h.2.2.2.2.2 u).mpr ⟨⟨_,a⟩,by
      rw [Finset.union_eq_left.mpr pay,← h.2.2.2.1]; exact h.2.1.2⟩
  · intro ε
    unfold Price086.bill86
    rw [eq,← Coupling.cost.2.1,Coupling.cost.2.2,mul_comm]
  · intro t v
    rw [← eq]
    exact Close124.fitsAfter C _ e v

theorem original (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (n : ℕ) :
    HeldGrid138.OriginalRun C hr b 0 ∧ Complete C hr b Coupling.trial served ∧
    Complete C hr b (block n) (held n) ∧
    Complete C hr b (atSix n) (room101 2 (held n)) ∧
    Complete C hr b ((atSix n).append outbound) (room101 2 (room101 2 (held n))) ∧
    Complete C hr b (block (n+1)) (held (n+1)) := by
  obtain ⟨a,h,_⟩ := Mirror209.named C hc hr b
  have e (j : ℕ) : Complete C hr b (block j) (held j) :=
    extend C hr b _ _ _ _ h (cycles j).1 (cycles j).2
      (Profile210.preservesTask C hr (x:=served) rfl rfl h.2.2.1)
  have pay : charge outbound ⊆ keys := by rw [outbound,lapCharge101]; exact Finset.empty_subset _
  have f : Complete C hr b (atSix n) (room101 2 (held n)) :=
    extend C hr b _ _ _ _ (e n) (lapRun101 2 _) pay
      (Profile210.preservesTask C hr (x:=served) rfl rfl h.2.2.1)
  exact ⟨a,h,e n,f,extend C hr b _ _ _ _ f (lapRun101 2 _) pay
    (Profile210.preservesTask C hr (x:=served) rfl rfl h.2.2.1),e (n+1)⟩

theorem repeated (n : ℕ) :
    let x := held n
    let J := joint ((4 : ℤ)^n,0) origin
    let Y := (middle x).1.2 site east
    let Z := (room101 2 x).1.2 site far
    Y = rowsOf localMix J ∧ (middle x).1.2 site west = rowsOf partner Y ∧
    Z = rowsOf localMix Y ∧ Z = rowsOf swapScale J ∧
    six (rest (room101 2 x).1.2) site site = zeroJ ∧
    six (isolate (room101 2 x).1.2) site site = (room101 2 (room101 2 x)).1.2 site site := by
  intro x J Y Z
  have f : (middle x).1.2 = fourth (seed J) := congrArg fourth (shape n)
  have s : (room101 2 x).1.2 = six (seed J) := congrArg six (shape n)
  have h : gainPair false J = J := by simp [J,joint,origin,num,cmul,gainPair]
  unfold Y Z
  rw [s,f,eastFour,westFour,remote,square,alone,show x = held n from rfl,nextReading]
  refine ⟨rfl,rfl,rfl,rfl,cancellation J h,?_⟩
  ext <;> simp only [J,joint,num,cmul,pow_succ] <;> ring
end

end Seeker.Relay211
