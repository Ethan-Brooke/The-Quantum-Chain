/-
APF Foundation Ledger — private research, Seeker 210
name: APFSeeker_one_fresh_test_is_necessary_and_sufficient_to_break_a_three_key_comparison
title: A separating single fresh test gives the exact threshold for spent prefix admission
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209. Original APFOne fragment semantics.
statement: A separating single fresh test gives the exact threshold for spent prefix admission. Scope is the original spent union on the indicated rooms and the separately priced tests.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheRemainingReceiverTestsAndTwoFreshAddresses

set_option autoImplicit false
namespace Seeker.Profile210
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
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
noncomputable section

theorem runOne (f : Fr gTwo gTwo) (x : Room) :
    (∃ z, Executes step (Word.single f) x z) ↔ runs f x := by
  exact ⟨fun ⟨_,_,⟨a,_⟩,_⟩ => a,fun a => ⟨_,_,⟨a,rfl⟩,rfl⟩⟩

theorem flyThen (x : Room) (w : Word Fr gTwo gTwo) :
    (∃ z, Executes step (flightWord91.append w) x z) ↔ (∃ z, Executes step w (move91 x) z) := by
  constructor
  · rintro ⟨z,e⟩
    obtain ⟨y,h,r⟩ := (executes_append step _ _ _ _).mp e
    rw [((Lineage091.lapRuns91 _ _).1.mp h)] at r
    exact ⟨_,r⟩
  · rintro ⟨z,r⟩
    exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,(Lineage091.lapRuns91 _ _).1.mpr rfl,r⟩⟩

theorem cost (p : Bool) : extraTest p (ask p) ∧ extraTest p (flightWord91.append (ask p)) := by
  have a : charge (ask p) = {address p} := by
    cases p <;> simp [ask,req,address,charge,Word.single,keptByFragments,keptFrag,TiedGrid.kf,inlE]
  have b : address p ∉ keys := by
    change address p ∉ resource gTwo (pKeepTwo site).val
    rw [ServingMotion.original_records]
    cases p <;> simp [address,TiedGrid.wayRec,TiedGrid.pairRec,inlE,inrE]
  have e (w : Word Fr gTwo gTwo) (pay : charge w = {address p}) : extraTest p w := by
    refine ⟨pay,b,?_⟩
    intro l h
    have paid : charge (l.append w) = insert (address p) keys := by
      rw [charge_append,h,pay,Finset.union_comm,Finset.singleton_union]
    have size : keys.card = 3 := by
      have t := ServingMotion.exact_bill site
      change (keys.card : NNReal) = 3 at t
      exact_mod_cast t
    have price : calibration gTwo (charge (l.append w)) = 4 := by
      change ((charge (l.append w)).card : NNReal) = 4
      rw [paid,Finset.card_insert_of_notMem b,size]
      norm_num
    exact ⟨paid,price,fun ε => by unfold Price086.bill86; rw [price,mul_comm]⟩
  exact ⟨e _ a,e _ (by rw [charge_append,(Lineage091.lapRuns91 served served).2,Finset.empty_union,a])⟩

theorem belowFour {x y : Room} (s : inView x y) (C : NNReal) (h : cap C gTwo < 4) :
    paid C x = paid C y := by
  funext u
  apply propext
  unfold paid
  apply and_congr_left
  intro lim
  have v := lt_of_le_of_lt lim h
  change ((keys ∪ charge u.2).card : NNReal) < 4 at v
  have t : (keys ∪ charge u.2).card < 4 := by exact_mod_cast v
  have sub := (Before117.paidKeys Coupling.trial u.2 Coupling.cost.2.1).mp
    (by rw [charge_append,Coupling.cost.2.1]; omega)
  exact (s _ sub).1

theorem threshold {x y : Room} (s : inView x y) (C : NNReal)
    {p : Bool} {w : Word Fr gTwo gTwo} (bill : extraTest p w) (different : separates x y w) :
    paid C x = paid C y ↔ cap C gTwo < 4 := by
  refine ⟨fun eq => ?_,belowFour s C⟩
  by_contra! large
  have a : paid C x ⟨gTwo,w⟩ := by
    refine ⟨different.1,?_⟩
    have c := (bill.2.2 Coupling.trial Coupling.cost.2.1).2.1
    rw [charge_append,Coupling.cost.2.1] at c
    change calibration gTwo (keys ∪ charge w) ≤ cap C gTwo
    rw [c]
    exact large
  rw [eq] at a
  exact different.2 a.1
end

end Seeker.Profile210
