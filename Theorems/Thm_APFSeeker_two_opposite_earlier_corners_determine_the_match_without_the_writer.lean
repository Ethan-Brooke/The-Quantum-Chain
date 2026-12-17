/-
APF Foundation Ledger — private research, Seeker 243
name: APFSeeker_two_opposite_earlier_corners_determine_the_match_without_the_writer
title: Two earlier complex amplitudes characterize the match on the supplied packet family
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Knock132 and Seeker 242.
statement: Two earlier complex amplitudes characterize the match on the supplied packet family. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_ordered_signs_select_a_match_exactly_at_an_odd_relative_turn
import Theorems.Thm_APFSeeker_both_incoming_fields_serve_the_full_task_with_the_original_word_and_keys

set_option autoImplicit false

namespace Seeker.Raw243

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.RingTest (D J rev readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFMark.Inside (signZ twoModulators)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242

open APFPaper6.MarkGrid (ahead behind)

/-- At opposite corners of the earlier field read the first complex slot of
the indicated rows. These are numerical evaluations, not native detectors. -/
theorem corners (u : Joint2) :
    let F := packet (onlyAtJ site site u)
    let a := (F site ⟨-1,-1,-1⟩).2
    let b := (F site ⟨1,1,1⟩).1
    (a.r,a.x) = (u.2.r,u.2.x) ∧ (b.r,b.x) = (-u.1.y,-u.1.z) := by
  simp [packet,backRow,back,onlyAtJ,site,ahead,behind,V3.ext_iff,zeroJ]

theorem priorTest (u : Joint2) :
    let F := packet (onlyAtJ site site u)
    let a := (F site ⟨-1,-1,-1⟩).2
    let b := (F site ⟨1,1,1⟩).1
    ((a.r,a.x) = (b.r,b.x) ∧ (b.r,b.x) ≠ (0,0)) ↔ opposed u ∧ alive u := by
  intro F a b
  rw [(corners u).1,(corners u).2]
  simp [opposed,alive]

theorem rawTest (x y : D) :
    let F := packet (onlyAtJ site site (pairOf (row x) (row y)))
    let a := (F site ⟨-1,-1,-1⟩).2
    let b := (F site ⟨1,1,1⟩).1
    ((a.r,a.x) = (b.r,b.x) ∧ (b.r,b.x) ≠ (0,0)) ↔ y = J x ∨ y = rev (J x) :=
  (priorTest _).trans (oddTurn x y)

theorem atSource (i j : Bool) :
    let F := (earlier i j).1.2
    let a := (F site ⟨-1,-1,-1⟩).2
    let b := (F site ⟨1,1,1⟩).1
    ((a.r,a.x) = (b.r,b.x) ∧ (b.r,b.x) ≠ (0,0)) ↔ i = j := by
  refine (priorTest (factors i j)).trans ?_
  cases i <;> cases j <;> simp [opposed,alive,factors,pairOf,TwoWays.cmul]

end Seeker.Raw243
