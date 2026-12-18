/-
APF Foundation Ledger — private research, Seeker 283
name: APFSeeker_the_uniform_return_commutes_with_two_knocks_and_fails_the_fixed_test_for_one
title: The common half turn passes the full future test while a single knock changes the paid answer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193, 281 and 282 and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: The common half turn passes the full future test while a single knock changes the paid answer. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_identical_local_returns_on_both_rings_fix_the_origin_and_restore_every_profile_on_repetition

set_option autoImplicit false

namespace Seeker.Orient283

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
open Seeker.Setting282 (common)
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}


theorem nextGrid (x : Room) : (next x).1 = x.1 := rfl

theorem halfOrder (h : served C hr b w s a) :
    joined C hr b (((w.append both).append both).append uniformWord)
      (((w.append uniformWord).append both).append both)
      (uniformEnd (next (next s))) (next (next (uniformEnd s))) := by
  obtain ⟨l,g⟩ := uniform (commonPaid (commonPaid h))
  obtain ⟨r,f⟩ := uniform h
  have e : ∀ p : Fin 4, -(p+1+1) = -p+1+1 := by decide
  have k : reversePair (common (common a)) = common (common (reversePair a)) :=
    Prod.ext (e a.1) (e a.2)
  rw [k] at l
  apply Own281.samePhase l (commonPaid (commonPaid r))
  rw [g,nextGrid,nextGrid,nextGrid,nextGrid,f]

theorem singleOrder (h : served C hr b w s a) :
    let u := (w.append both).append uniformWord
    let v := (w.append uniformWord).append both
    let x := uniformEnd (next s)
    let y := next (uniformEnd s)
    let i := InClass C gTwo (launch b) ⟨gTwo,offer u⟩
    let j := InClass C gTwo (launch b) ⟨gTwo,offer v⟩
    served C hr b u x (reversePair (common a)) ∧
    served C hr b v y (common (reversePair a)) ∧ x.1 = y.1 ∧
    residual C x ≠ residual C y ∧ Seeker.Return.cls C x ≠ Seeker.Return.cls C y ∧
    (i ↔ ¬j) ∧ (i → Complete C hr b (offer u) x) ∧ (j → Complete C hr b (offer v) y) ∧
    charge (offer u) = keys ∧ charge (offer v) = keys := by
  obtain ⟨l,g⟩ := uniform (commonPaid h)
  obtain ⟨p,f⟩ := uniform h
  have r := commonPaid p
  have e : ∀ t : Fin 4, -(t+1) ≠ -t+1 := by decide
  have ne : residual C (uniformEnd (next s)) ≠ residual C (next (uniformEnd s)) :=
    fun z => e a.1 (congrArg Prod.fst (Frame194.recover l r z))
  obtain ⟨lp,lo,lf⟩ := fixedRead l
  obtain ⟨rp,ro,rf⟩ := fixedRead r
  have field : (uniformEnd (next s)).1 = (next (uniformEnd s)).1 := by
    rw [g,nextGrid,nextGrid,f]
  refine ⟨l,r,field,ne,fun z => ne (Profile186.toSpent C _ _ z),?_,
    fun i => lo (lp.mp i),fun j => ro (rp.mp j),lf,rf⟩
  rw [lp,rp]
  have opp : ∀ t : Fin 4, (eight (-(t+1)) 3 = true ↔ ¬eight (-t+1) 3 = true) := by decide
  exact opp a.1

end Seeker.Orient283
