/-
APF Foundation Ledger — private research, Seeker 282
name: APFSeeker_one_paid_feedback_question_detects_a_complete_setting_in_any_list_of_sets_knocks_and_swaps
title: On settings knocks and swaps a single paid feedback test recognizes an invertible action by two compared trials
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 281, Sib OwnSteps and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: On settings knocks and swaps a single paid feedback test recognizes an invertible action by two compared trials. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_setting_list_is_reversible_on_the_held_pair_exactly_when_it_has_no_absolute_setting

set_option autoImplicit false

namespace Seeker.Setting282

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight input)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFOccupant.RingWordsSpread (RMove)
open APFOccupant.RingWords (knockAtCtx permCtx)
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord)
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open APFSib.MobiusOccupant.OwnSteps (ownStep ownStepCtx)
open Seeker.Split150 (tick)
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

theorem bitIff (v : List Block) (p : Pair) :
    (input (action v (common p)).1 = true ↔ input (action v p).1 = true) ↔
      ¬Function.Injective (action v) := by
  rw [reversible]
  constructor
  · intro h r
    obtain ⟨t,e⟩ := representation v r
    rw [e,e,commutes] at h
    have f : ∀ a : Fin 4, ¬(input (a+1) = true ↔ input a = true) := by decide
    exact f (Own281.turns t p).1 h
  · intro h
    have eq : input (action v (common p)).1 = input (action v p).1 :=
      congrArg Prod.fst (constantSides v h (common p) p)
    rw [eq]

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem probe (h : served C hr b w s a) :
    let v := w.append (readCell (.inr 0))
    (InClass C gTwo (launch b) ⟨gTwo,v⟩ ↔ input a.1 = true) ∧
    (InClass C gTwo (launch b) ⟨gTwo,v⟩ → Complete C hr b v s) ∧ charge v = keys := by
  have e : Cells151.bit s (.inr 0) = input a.1 := congrArg Prod.fst h.2.2.1
  have t := Cells151.completeRead C hr b w s h.1 (.inr 0)
  rw [e] at t
  exact ⟨t.1,fun p => t.2.1 (t.1.mp p),t.2.2⟩

theorem compare (h : served C hr b w s a) (v : List Block) :
    let x := w.append (script v)
    let z := result v s
    let y := ((w.append (nativeWord 0)).append (nativeWord 1)).append (script v)
    let k := result v (after 1 (after 0 s))
    let u := x.append (readCell (.inr 0))
    let r := y.append (readCell (.inr 0))
    let l := InClass C gTwo (launch b) ⟨gTwo,u⟩
    let d := InClass C gTwo (launch b) ⟨gTwo,r⟩
    Complete C hr b x z ∧ Complete C hr b y k ∧
    (l → Complete C hr b u z) ∧ (d → Complete C hr b r k) ∧
    charge u = keys ∧ charge r = keys ∧
    ((d ↔ l) ↔ ¬Function.Injective (action v)) := by
  have x := (listPaid h v).1
  have y := (listPaid (secondPaid (firstPaid h)) v).1
  have l := probe x
  have r := probe y
  refine ⟨x.1,y.1,l.2.1,r.2.1,l.2.2,r.2.2,?_⟩
  exact (iff_congr r.1 l.1).trans (bitIff v a)

end Seeker.Setting282
