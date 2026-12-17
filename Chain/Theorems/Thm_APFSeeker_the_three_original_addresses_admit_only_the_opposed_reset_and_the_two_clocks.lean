/-
APF Foundation Ledger — private research, Seeker 209
name: APFSeeker_the_three_original_addresses_admit_only_the_opposed_reset_and_the_two_clocks
title: At the three original addresses the only available grid making is an opposed pair reset
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 510, Builder 760, Seeker 102 and 138. The original APFOne fragment semantics.
statement: At the three original addresses the only available grid making is an opposed pair reset. Scope is the specified raw field and the original word grammar.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_free_second_tick_with_two_live_extremes_cannot_hide_a_missing_predecessor

set_option autoImplicit false

namespace Seeker.Mirror209

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open Seeker.Coupling (height neighbors)

open APFOne.WeylStep APFOne.DiracWalk
open APFOne.TicksBeforePair (site)
open Complex (I)
noncomputable section

open APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (keys)

theorem wider {k : Fin 3} {F : JField} (h : Old k F) : Trail k F := by
  induction h with
  | seed a p J => exact .pair a p p false J
  | more _ ih => exact .more ih

theorem narrow2 {k : Fin 3} {F : JField} (a : narrow k F) : narrow (k+1) (tickSecond (k+1) F) := by
  rcases a with h|h
  · exact Or.inl (passRim h _)
  exact Or.inr (.more h)

theorem narrow1 {k : Fin 3} {F : JField} (a : narrow k F) (j : Fin 3) : narrow k (tickFirst j F) := by
  rcases a with h|h
  · exact Or.inl (nextRim h _)
  induction h with
  | seed k p J =>
    apply Or.inl
    rw [swap1,flipPair]
    exact pairStep _ _ _ _ _
  | more _ ih => rw [ticks]; exact narrow2 ih

theorem narrowTurn {k : Fin 3} {F : JField} (a : narrow k F) : narrow k (turnField F) := by
  rcases a with h|h
  · apply Or.inl; rw [turnFlip]; exact turnRim h
  apply Or.inr
  induction h with
  | seed k p J => rw [turnPair]; exact .seed k p _
  | more _ ih => rw [turnTick]; exact .more ih

theorem onKeys {g h : Ctx} (f : Fr g h) (x : St g) (s : narrow g.1.2 x.1.2)
    (price : keptFrag gTwo g h f ⊆ keys) : narrow h.1.2 (act f x).1.2 := by
  have old (r : TiedGrid.Rc) (mm : Sum.inl r ∈ keys) : r = TiedGrid.pairRec (0,0) site false := by
    change Sum.inl r ∈ resource gTwo (pKeepTwo site).val at mm
    rw [ServingMotion.original_records] at mm
    simpa [inlE,inrE] using mm
  cases f with
  | marks _ _ => exact s
  | knockBoth _ => exact narrowTurn s
  | grid _ f =>
    cases f with
    | rd _ _ _ => exact s
    | rdPair _ _ => exact s
    | mk w p b =>
      rename_i c _
      have e := old (TiedGrid.wayRec w c p b) (price (by simp [keptFrag,TiedGrid.kf,inlE]))
      simp [TiedGrid.wayRec,TiedGrid.pairRec] at e
    | mkPair p b =>
      rename_i c _
      have e := old (TiedGrid.pairRec c p b) (price (by simp [keptFrag,TiedGrid.kf,inlE]))
      have eq : b = false := by simp [TiedGrid.pairRec] at e; tauto
      subst b
      exact Or.inr (.seed _ p _)
    | tick1 => exact narrow1 s _
    | tick2 => exact narrow2 s

theorem onBudget {g h : Ctx} {x : St g} {y : St h} (w : Word Fr g h)
    (e : Executes step w x y) (s : narrow g.1.2 x.1.2) (p : charge w ⊆ keys) :
    narrow h.1.2 y.1.2 := by
  induction w with
  | nil _ => cases e; exact s
  | cons f u ih =>
    obtain ⟨_,⟨_,rfl⟩,tail⟩ := e
    change keptFrag gTwo _ _ f ∪ charge u ⊆ keys at p
    obtain ⟨a,b⟩ := Finset.union_subset_iff.mp p
    exact ih tail (onKeys f _ s a) b

theorem mustOld {k : Fin 3} {X : Wave} {F : JField} (h : narrow k F)
    (u : stays X) (r : both X) (e : see F = X) : possibleOld k X := by
  subst X
  exact ⟨F,firstPart (Or.imp_right Or.inr h) u r,rfl⟩

theorem undoOld {k : Fin 3} {X : Wave} (u : two (move (k+1) X))
    (p : possibleOld (k+1) (move (k+1) X)) : possibleOld k X := by
  obtain ⟨F,h,e⟩ := p
  generalize hk : k + 1 = j at h
  cases h with
  | seed _ q J =>
    obtain ⟨r,s,n,l,d⟩ := u
    rw [← e] at l d
    by_cases a : r = q
    · exfalso; apply d; apply (zeroRead _).mpr
      simp [onlyAtJ,show s ≠ q from by subst q; exact Ne.symm n]
    · exfalso; apply l; apply (zeroRead _).mpr; simp [onlyAtJ,a]
  | @more i G hh =>
    have ii : k = i := add_right_cancel hk
    subst i
    rw [tickReads] at e
    exact ⟨G,hh,injMove _ e⟩
end

end Seeker.Mirror209
