/-
APF Foundation Ledger — private research, Seeker 245
name: APFSeeker_the_earlier_field_conditions_are_invariant_under_the_only_allowed_focused_changes
title: The three field conditions are unchanged by every available phase at full focus
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242, Raw243 and Loader244.
statement: The three field conditions are unchanged by every available phase at full focus. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_four_corners_need_no_mark_assignment_to_decide_whether_a_window_fits
import Theorems.Thm_APFSeeker_the_inlet_remembers_each_amplitude_and_the_product_test_is_preserved_by_the_common_turn

set_option autoImplicit false

namespace Seeker.Past245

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
open Seeker.Fork240 Seeker.Source241 Seeker.Source242 Seeker.Raw243
open APFPaper6.MarkWorld (SideOpen relay)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFPaper6.TwoWaysGrid (swapJ openSecondAt madeF madePairF)
open APFOne.CornerScalar (field joint num)
open Seeker.Coupling (height)
open Seeker.Loader244 (inlet demand light full)
open Seeker.Knock132 (afterMem nativeWord after)

theorem fitsTurn (p : Joint2) : fits (turnJ p) ↔ fits p := by
  unfold fits
  rw [axes,axes]
  exact invariants p

theorem eightCancel (p q : Joint2) (e : joint (8,0) p = joint (8,0) q) : p = q := by
  simp [joint,num,TwoWays.cmul,Num4.ext_iff] at e
  rw [Prod.ext_iff,Num4.ext_iff,Num4.ext_iff]
  omega

theorem turnScale (p : Joint2) : turnJ (joint (8,0) p) = joint (8,0) (turnJ p) := by
  simp [turnJ,turnInPlace,uTurn,qmul,joint,num,TwoWays.cmul]

theorem fourJoint (p : Joint2) : turnJ (turnJ (turnJ (turnJ p))) = p := by
  simp [turnJ,turnInPlace,uTurn,qmul]

theorem keep (v : Joint2) :
    (∃ p, fits p ∧ turnJ v = joint (8,0) p) ↔ ∃ p, fits p ∧ v = joint (8,0) p := by
  constructor
  · rintro ⟨p,h,e⟩
    refine ⟨turnJ (turnJ (turnJ p)),?_,?_⟩
    · rwa [fitsTurn,fitsTurn,fitsTurn]
    · rw [← turnScale,← turnScale,← turnScale,← e,fourJoint]
  · rintro ⟨p,h,rfl⟩
    exact ⟨turnJ p,(fitsTurn p).mpr h,turnScale p⟩

theorem keepField (F G : JField) (e : phaseOf F G) :
    (∃ p, fits p ∧ F site site = joint (8,0) p) ↔
      ∃ p, fits p ∧ G site site = joint (8,0) p := by
  obtain ⟨a,b,u,rfl⟩ := e
  let q := G site site
  change (∃ p, fits p ∧ joint (a,b) q = joint (8,0) p) ↔ _
  rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h : joint (1,0) q = q := by simp [joint,num,TwoWays.cmul]
    rw [h]
  · have h : joint (-1,0) q = turnJ (turnJ q) := by
      simp [joint,num,TwoWays.cmul,turnJ,turnInPlace,uTurn,qmul]
    rw [h,keep,keep]
  · have h : joint (0,1) q = turnJ q := by
      simp [joint,num,TwoWays.cmul,turnJ,turnInPlace,uTurn,qmul]
    rw [h,keep]
  · have h : joint (0,-1) q = turnJ (turnJ (turnJ q)) := by
      simp [joint,num,TwoWays.cmul,turnJ,turnInPlace,uTurn,qmul]
    rw [h,keep,keep,keep]

end Seeker.Past245
