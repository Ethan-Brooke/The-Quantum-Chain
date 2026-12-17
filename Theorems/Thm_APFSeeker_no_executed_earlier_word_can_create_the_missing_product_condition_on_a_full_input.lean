/-
APF Foundation Ledger — private research, Seeker 245
name: APFSeeker_no_executed_earlier_word_can_create_the_missing_product_condition_on_a_full_input
title: Every possible matching history already needs the determinant and scale conditions on a fully live inlet
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242, Raw243 and Loader244.
statement: Every possible matching history already needs the determinant and scale conditions on a fully live inlet. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_earlier_field_conditions_are_invariant_under_the_only_allowed_focused_changes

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

open Seeker.Loader244 (rigidity atHome shape lapHere eight allLive)

theorem keepFocus (p : Joint2) :
    (∃ q, fits q ∧ (onlyAtJ site site (joint (8,0) p)) site site = joint (8,0) q) ↔ fits p := by
  simp only [onlyAtJ, and_self, if_true]
  constructor
  · rintro ⟨q,h,e⟩
    exact (eightCancel p q e).symm ▸ h
  · exact fun h => ⟨p,h,rfl⟩

theorem beforeAny {s t : Room} (w : W) (e : Executes step w s t)
    (p q : Joint2) (l : light p) (k : light q)
    (a : s.1.2 = inlet p) (b : t.1.2 = inlet q) : fits p ↔ fits q := by
  let v := FieldLap130.lap false
  have z := (executes_append step w v s _).mpr ⟨t,e,FieldLap130.run false t⟩
  obtain ⟨i,j,⟨f,_,g,_,_⟩,r⟩ := rigidity v (FieldLap130.run false s) (by
    rw [lapHere p s a]
    exact atHome _ (eight p l))
  obtain ⟨n,m,⟨h,_,d,_,_⟩,u⟩ := rigidity _ z (by
    rw [lapHere q t b]
    exact atHome _ (eight q k))
  rw [uniqueEdge f h,uniqueEdge g d,lapHere p s a] at r
  rw [lapHere q t b] at u
  exact (keepFocus p).symm.trans ((keepField _ _ r).trans
    ((keepField _ _ u).symm.trans (keepFocus q)))

theorem demandFits (s : Room) (h : stable s) : fits (demand s.2) := by
  rw [Loader244.demandFormula s.2 h]
  have j := naturalSize (view s).1 (view s).2.1
  exact ⟨(axes _).mpr j.1,j.2⟩

theorem anyHit {s t : Room} (w : W) (h : hit w s t) (p : Joint2) (l : light p)
    (a : s.1.2 = inlet p) : fits p := by
  obtain ⟨v,_,u,z,_,e,i,b,_,_,j,_⟩ := h
  let y := Knock132.after 0 u
  have r : Executes step twiceHere u (Knock132.after 0 y) :=
    (executes_append step _ _ _ _).mpr ⟨y,Knock132.nativeRuns 0 u,Knock132.nativeRuns 0 y⟩
  have same := (First224.separate _ b r).1 rfl
  rw [same] at j
  exact (beforeAny v e p (demand u.2) l (allLive _ i) a j).mpr (demandFits u i)

end Seeker.Past245
