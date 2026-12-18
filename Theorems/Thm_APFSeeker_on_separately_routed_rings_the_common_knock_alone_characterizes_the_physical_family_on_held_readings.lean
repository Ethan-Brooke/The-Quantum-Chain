/-
APF Foundation Ledger — private research, Seeker 282
name: APFSeeker_on_separately_routed_rings_the_common_knock_alone_characterizes_the_physical_family_on_held_readings
title: On separately routed rings respecting the common knock gives an actual paid realization by knocks and exchange
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 281, Sib OwnSteps and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: On separately routed rings respecting the common knock gives an actual paid realization by knocks and exchange. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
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

/-- The four-cycle forces a translation. No additivity or injectivity premise. -/
theorem shift (f : Fin 4 → Fin 4) (h : ∀ p, f (p+1) = f p + 1) (p : Fin 4) :
    f p = p + f 0 := by
  have a : f 1 = f 0 + 1 := h 0
  have b : f 2 = f 1 + 1 := h 1
  have c : f 3 = f 2 + 1 := h 2
  have x : ∀ v : Fin 4, v+1+1 = 2+v := by decide
  have y : ∀ v : Fin 4, v+1+1+1 = 3+v := by decide
  fin_cases p
  · exact (zero_add _).symm
  · exact a.trans (add_comm _ _)
  · exact (show f 2 = 2 + f 0 by rw [b,a,x])
  · exact (show f 3 = 3 + f 0 by rw [c,b,a,y])

theorem generate (e : Bool) (d : Pair) :
    ∃ t : List Own281.Move, ∀ p, Own281.turns t p = Own281.rotate e d p := by
  let swap : List Own281.Move := if e then [.exch (Equiv.swap 0 1)] else []
  have base : ∀ p, Own281.turns swap p = Own281.rotate e (0,0) p := by
    intro p
    cases e
    · simp [swap,Own281.turns,Own281.rotate]
    · simp [swap,Own281.turns,Own281.phases,Own281.rotate]
  have go : ∀ b : Pair, (∃ t : List Own281.Move, ∀ p, Own281.turns t p = Own281.rotate e b p) →
      (∃ t : List Own281.Move, ∀ p, Own281.turns t p = Own281.rotate e (b.1+1,b.2) p) ∧
      (∃ t : List Own281.Move, ∀ p, Own281.turns t p = Own281.rotate e (b.1,b.2+1) p) := by
    rintro b ⟨t,h⟩
    constructor
    · refine ⟨.knock 0 :: t,fun p => ?_⟩
      rw [Own281.turns,h]
      cases e <;> simp [Own281.phases,Own281.rotate,add_assoc]
    · refine ⟨.knock 1 :: t,fun p => ?_⟩
      rw [Own281.turns,h]
      cases e <;> simp [Own281.phases,Own281.rotate,add_assoc]
  have a : ∀ p : Fin 4, ∃ t : List Own281.Move, ∀ r, Own281.turns t r = Own281.rotate e (p,0) r := by
    have b := go (0,0) ⟨swap,base⟩
    have c := go (1,0) b.1
    have f := go (2,0) c.1
    intro p
    fin_cases p
    · exact ⟨swap,base⟩
    · exact b.1
    · exact c.1
    · exact f.1
  obtain ⟨p,q⟩ := d
  have b := go (p,0) (a p)
  have c := go (p,1) b.2
  have f := go (p,2) c.2
  fin_cases q
  · exact a p
  · exact b.2
  · exact c.2
  · exact f.2

theorem routed (F : Pair → Pair) (e : Bool) (f g : Fin 4 → Fin 4)
    (route : ∀ p : Pair, F p = if e then (f p.2,g p.1) else (f p.1,g p.2)) :
    (∀ p, F (common p) = common (F p)) ↔
    (∃ t : List Own281.Move, ∀ p, F p = Own281.turns t p) := by
  constructor
  · intro h
    have both (p : Fin 4) : (f (p+1),g (p+1)) = (f p+1,g p+1) := by
      have z := h (p,p)
      rw [route,route] at z
      cases e <;> exact z
    have l := shift f (fun p => congrArg Prod.fst (both p))
    have r := shift g (fun p => congrArg Prod.snd (both p))
    obtain ⟨t,ht⟩ := generate e (f 0,g 0)
    refine ⟨t,fun p => ?_⟩
    rw [route,ht]
    cases e
    · exact Prod.ext (l _) (r _)
    · exact Prod.ext (l _) (r _)
  · rintro ⟨t,ht⟩ p
    rw [ht,ht,commutes]

end Seeker.Setting282
