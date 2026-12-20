/-
APF Foundation Ledger — private research, Seeker 282
name: APFSeeker_every_setting_list_runs_on_the_original_paid_pair_and_the_first_setting_merges_held_inputs
title: Every block executes and the presence of a fixed setting forces the final pair of input signs to be constant
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 281, Sib OwnSteps and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: Every block executes and the presence of a fixed setting forces the final pair of input signs to be constant. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_FixedListsOfOrdinaryRingMovesAndCompleteSideSettings
import Theorems.Thm_APFSeeker_the_fixed_side_operation_on_every_reached_phase_pair_keeps_the_original_service_and_bill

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem listPaid (h : served C hr b w s a) (v : List Block) :
    served C hr b (w.append (script v)) (result v s) (action v a) ∧ (result v s).1 = s.1 := by
  induction v with
  | nil => rw [script,Word.append_nil]; exact ⟨h,rfl⟩
  | cons m v ih =>
    cases m with
    | inl t =>
      rw [script,← Word.append_assoc]
      exact ⟨Own281.runPaid ih.1 t,(Own281.runGrid t _).trans ih.2⟩
    | inr z =>
      rw [script,← Word.append_assoc]
      exact ⟨paid ih.1 z,(execute z _).2.2.1.trans ih.2⟩

theorem appendTurns (u v : List Own281.Move) (p : Pair) :
    Own281.turns (u ++ v) p = Own281.turns u (Own281.turns v p) := by
  induction u with
  | nil => rfl
  | cons m u ih => rw [List.cons_append,Own281.turns,ih]; rfl

theorem representation (v : List Block) (h : relative v) :
    ∃ t : List Own281.Move, ∀ p, action v p = Own281.turns t p := by
  induction v with
  | nil => exact ⟨[],fun _ => rfl⟩
  | cons m v ih =>
    cases m with
    | inr => exact False.elim h
    | inl u =>
      obtain ⟨t,ht⟩ := ih h
      exact ⟨u ++ t,fun p => by rw [action,ht,appendTurns]⟩

theorem signShift : ∀ r t p : Fin 4, input r = input t → input (r+p) = input (t+p) := by
  decide +kernel

theorem congruent (t : List Own281.Move) (p q : Pair) (e : sides p = sides q) :
    sides (Own281.turns t p) = sides (Own281.turns t q) := by
  obtain ⟨z,d,h⟩ := Own281.normal t
  have l : input p.1 = input q.1 := congrArg Prod.fst e
  have r : input p.2 = input q.2 := congrArg Prod.snd e
  rw [h,h]
  cases z
  · exact Prod.ext (signShift _ _ d.1 l) (signShift _ _ d.2 r)
  · exact Prod.ext (signShift _ _ d.1 r) (signShift _ _ d.2 l)

theorem constantSides (v : List Block) (h : ¬relative v) (p q : Pair) :
    sides (action v p) = sides (action v q) := by
  induction v with
  | nil => exact False.elim (h trivial)
  | cons m v ih =>
    cases m with
    | inl t => exact congruent t _ _ (ih h)
    | inr z =>
      simp only [action,sides,onPair,targetSide]

end Seeker.Setting282
