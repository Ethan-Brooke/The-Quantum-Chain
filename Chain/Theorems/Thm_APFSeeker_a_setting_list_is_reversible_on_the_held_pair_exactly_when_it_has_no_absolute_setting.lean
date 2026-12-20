/-
APF Foundation Ledger — private research, Seeker 282
name: APFSeeker_a_setting_list_is_reversible_on_the_held_pair_exactly_when_it_has_no_absolute_setting
title: Among lists of settings knocks and exchanges responding to a common knock already characterizes reversible action
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 281, Sib OwnSteps and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: Among lists of settings knocks and exchanges responding to a common knock already characterizes reversible action. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_every_setting_list_runs_on_the_original_paid_pair_and_the_first_setting_merges_held_inputs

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

theorem rotateCommon (e : Bool) (d p : Pair) :
    Own281.rotate e d (common p) = common (Own281.rotate e d p) := by
  cases e <;> simp [Own281.rotate,common,add_right_comm]

theorem commutes (t : List Own281.Move) (p : Pair) :
    Own281.turns t (common p) = common (Own281.turns t p) := by
  obtain ⟨e,d,r⟩ := Own281.normal t
  rw [r,r]
  exact rotateCommon e d p

theorem changed (p : Pair) : sides (common p) ≠ sides p := by
  have h : ∀ a : Fin 4, input (a+1) ≠ input a := by decide
  exact fun e => h p.1 (congrArg Prod.fst e)

/-- A test at one incoming phase pair. No calibration of the result is needed. -/
theorem response (v : List Block) (p : Pair) :
    sides (action v (common p)) ≠ sides (action v p) ↔ relative v := by
  constructor
  · intro h
    by_contra e
    exact h (constantSides v e _ _)
  · intro h
    obtain ⟨t,r⟩ := representation v h
    rw [r,r,commutes]
    exact changed _

theorem reversible (v : List Block) : Function.Injective (action v) ↔ relative v := by
  constructor
  · intro h
    have onto := (Finite.injective_iff_surjective).mp h
    obtain ⟨a,ha⟩ := onto (common (0,0))
    obtain ⟨b,hb⟩ := onto (0,0)
    by_contra bad
    have e := constantSides v bad a b
    rw [ha,hb] at e
    exact changed _ e
  · intro h
    obtain ⟨t,r⟩ := representation v h
    rw [funext r]
    exact Own281.injective t

theorem commonIff (v : List Block) (p : Pair) :
    action v (common p) = common (action v p) ↔ Function.Injective (action v) := by
  rw [reversible]
  constructor
  · intro eq
    apply (response v p).mp
    rw [eq]
    exact changed _
  · intro h
    obtain ⟨t,r⟩ := representation v h
    rw [r,r,commutes]

theorem matchIff (v : List Block) :
    (∃ t : List Own281.Move, ∀ p, action v p = Own281.turns t p) ↔
      Function.Injective (action v) := by
  constructor
  · rintro ⟨t,r⟩
    rw [funext r]
    exact Own281.injective t
  · intro h
    exact representation v ((reversible v).mp h)

end Seeker.Setting282
