/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_the_same_whole_local_joint_requires_opposite_signs_at_two_successive_positions_of_one_flight
title: The full local joint, book and unchanged memory collide at two successive tips with opposite count signs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: The full local joint, book and unchanged memory collide at two successive tips with opposite count signs. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_seventh_output_read_on_the_actual_flight_is_tested_and_the_complete_room_restored_for_the_old_price
import Theorems.Thm_APFSeeker_the_flight_phase_and_the_held_gate_have_the_same_four_step_period

set_option autoImplicit false

namespace Seeker.Mark216
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond)
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete home)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Prepare150 (atPhase reached knocks nextPhase)
open Seeker.Lineage091 (move91 flightWord91)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open Seeker.Return215 APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

theorem faceInj {z w : Num4} (e : toC z = toC w) : z = w := by
  obtain ⟨r,x,y,t⟩ := z
  obtain ⟨a,b,c,d⟩ := w
  have e1 := congrArg (fun q => q.1.re) e
  have e2 := congrArg (fun q => q.1.im) e
  have e3 := congrArg (fun q => q.2.re) e
  have e4 := congrArg (fun q => q.2.im) e
  simp [toC] at e1 e2 e3 e4
  rw [e1,e2,e3,e4]

theorem front (n : ℕ) :
    ∃ q, Coupling.height q = 3*((n:ℤ)+1) ∧
    (endpoint (n+1)).1.2 site q = (⟨4,0,0,0⟩,⟨0,4,0,0⟩) := by
  obtain ⟨q,_,_,_,h,_,_,_,e,_⟩ := tips n
  refine ⟨q,h,?_⟩
  change see (endpoint (n+1)).1.2 site q = _ at e
  apply Prod.ext
  · apply faceInj
    exact (congrArg Prod.fst e).trans (by norm_num [toC])
  · apply faceInj
    exact (congrArg Prod.snd e).trans (by norm_num [toC])

theorem collision (a : ℕ) (init : atPhase 0 (startAt a) 0) :
    ∃ q r : V3, Coupling.height q = 6 ∧ Coupling.height r = 9 ∧
    (room a 2).1.2 site q = (room a 3).1.2 site r ∧
    (room a 2).1.2 site q ≠ zeroJ ∧
    (endpoint 2).1.1 = (endpoint 3).1.1 ∧ (endpoint 2).2 = (endpoint 3).2 ∧
    signAt q = -1 ∧ signAt r = 1 ∧
    gateSeven (room a 2) = true ∧ gateSeven (room a 3) = false := by
  obtain ⟨q,h,e⟩ := front 1
  obtain ⟨r,j,f⟩ := front 2
  norm_num at h j
  simp only [sameGrid]
  refine ⟨q,r,h,j,e.trans f.symm,?_,rfl,rfl,?_,?_,?_,?_⟩
  · rw [e]
    decide
  · norm_num [signAt,h]
  · norm_num [signAt,j]
  · rw [phase a init 2]; rfl
  · rw [phase a init 3]; rfl

theorem localAlone :
    ¬ ∃ f : Joint2 → ℝ, ∀ (n : ℕ) (q : V3),
      (endpoint n).1.2 site q ≠ zeroJ → f ((endpoint n).1.2 site q) = signAt q := by
  rintro ⟨f,w⟩
  obtain ⟨q,h,e⟩ := front 1
  obtain ⟨r,j,k⟩ := front 2
  have a := w 2 q (by rw [e]; decide)
  have b := w 3 r (by rw [k]; decide)
  rw [e] at a
  rw [k] at b
  norm_num [signAt,h,j] at a b
  have eq := a.symm.trans b
  norm_num at eq

end

end Seeker.Mark216
