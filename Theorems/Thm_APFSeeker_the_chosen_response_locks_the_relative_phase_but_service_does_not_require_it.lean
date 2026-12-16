/-
APF Foundation Ledger — private research, Seeker 197
name: APFSeeker_the_chosen_response_locks_the_relative_phase_but_service_does_not_require_it
title: Two uses suffice for a permanent relative phase under this wire while a serviced bypass can break it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 196, the original ring tick, the two-bank reading, Paper 6 SideOpen and Sib Part 10.
statement: Two uses suffice for a permanent relative phase under this wire while a serviced bypass can break it. Original supplied receiver and chosen mark wiring only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_three_heading_patterns_have_distinct_paid_effects
import Theorems.Thm_APFSeeker_the_same_eight_ticks_without_the_feedback_serve_but_have_a_different_paid_reading

set_option autoImplicit false

namespace Seeker.Drive197

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFMark.Inside (twoModulators signZ Wire runWire drawCell)
open APFPaper6.TurnRule3 (Num4 weight)
open APFPaper6.MarkWorld (relay SideOpen partOn)
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89)
open Seeker.Interface149 (input eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Frame194 (Pair paired reading served vector)
open Seeker.Relay196 (bank members present reopened recoverWire)
open APFSib.Undoing (famSum)
open APFOne.RelativeRead (eqE)
open Seeker.Split150 (tick)

theorem afterTwo (a : Pair) : aligned (cycle (cycle a)) := by
  unfold aligned
  obtain ⟨p,q⟩ := a
  fin_cases p <;> fin_cases q <;> decide +kernel

theorem maintains (a : Pair) (e : aligned a) :
    cycle a = (a.1+1,a.2+1) ∧ weights (relay (vector a)) = (8,0) ∧
    ¬ aligned (a.1,a.2+1) := by
  obtain ⟨p,q⟩ := a
  change q+1 = p at e
  subst p
  unfold aligned
  fin_cases q <;> decide +kernel

theorem sharp (p : Fin 4) : ¬ aligned (cycle (p,p)) := by
  unfold aligned
  fin_cases p <;> decide +kernel

theorem permanent (a : Pair) (n : ℕ) : aligned (cycle^[n+2] a) := by
  rw [show n+2 = 2+n by omega,Function.iterate_add_apply]
  exact afterTwo _

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem locked (h : served C hr b w s a) (n : ℕ) :
    let x := endRoom^[n+2] s
    let v := repeatWord w (n+2)
    let d := cycle^[n+2] a
    served C hr b v x d ∧ aligned d ∧
    Complete C hr b (v.append present) (bank x) ∧
    measured x = (8,0) ∧
    served C hr b (v.append lap) (endRoom x) (d.1+1,d.2+1) ∧
    served C hr b (v.append bypass) (bypassRoom x) (d.1,d.2+1) ∧
    ¬ aligned (d.1,d.2+1) := by
  have hx := (chain h (n+2)).1
  have e := permanent a n
  obtain ⟨nextPhase,weightEq,broken⟩ := maintains _ e
  have d := law hx
  rw [nextPhase] at d
  exact ⟨hx,e,(Relay196.presentPaid hx).2,(actualMass hx).trans weightEq,
    d,bypassServes hx,broken⟩

end Seeker.Drive197
