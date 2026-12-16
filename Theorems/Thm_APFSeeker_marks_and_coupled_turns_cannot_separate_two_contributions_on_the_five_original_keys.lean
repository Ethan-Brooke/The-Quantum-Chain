/-
APF Foundation Ledger — private research, Seeker 201
name: APFSeeker_marks_and_coupled_turns_cannot_separate_two_contributions_on_the_five_original_keys
title: Every execution with at most nine second ticks and only the five keys keeps the two contributions linked
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 138, the original grid, opposed-pair writer and native clock.
statement: Every execution with at most nine second ticks and only the five keys keeps the two contributions linked. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_unequal_turns_on_the_two_rows_relate_the_two_received_values_at_the_diagonal
import Theorems.Thm_APFSeeker_every_executed_pair_making_on_the_five_old_keys_restarts_the_opposed_diagonal_flight

set_option autoImplicit false

namespace Seeker.Flanks201

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (gainPair madePairF)
open Seeker.Clock200

theorem turnTrack {n : ℕ} {k : Fin 3} {F : JField} (h : track n k F) :
    track n k (turnField F) := by
  obtain ⟨m,e,f,a,b,c,d,rfl⟩ := h
  refine ⟨m,e,f,-b,a,-d,c,?_⟩
  have eq (G : JField) : turnField G = CornerScalar.field (0,1) G := by
    funext p q
    apply Prod.ext <;> ext <;>
      simp [turnField,turnJ,turnInPlace,qmul,uTurn,CornerScalar.field,CornerScalar.joint,
        CornerScalar.num,TwoWays.cmul]
  rw [eq,← multiply,seed,← CornerScalar.localized]
  simp [seed,atom,CornerScalar.joint,CornerScalar.num,TwoWays.cmul]

theorem advance {n : ℕ} {g h : Ctx} {x : St g} (f : Fr g h)
    (a : track n g.1.2 x.1.2) (r : runs f x) (m : noFirstFrag f)
    (b : keptFrag gTwo g h f ⊆ fiveKeys) :
    track (n + travel f) h.1.2 (act f x).1.2 := by
  cases f with
  | marks => exact a
  | knockBoth => exact turnTrack a
  | @grid i j _ l =>
    cases l with
    | rd | rdPair => exact a
    | tick1 => exact False.elim m
    | tick2 => exact tickTrack a
    | mk w p s =>
      exact False.elim (noWay w i p s (b (by simp [keptFrag,TiedGrid.kf,inlE])))
    | mkPair p u =>
      apply restart (p := p) (u := u) (k := i) a r
      exact b (by simp [keptFrag,TiedGrid.kf,inlE])

theorem progress {g h : Ctx} {x : St g} {y : St h} (w : Word Fr g h)
    (go : Executes step w x y) (nf : noFirst w) (old : charge w ⊆ fiveKeys)
    {n : ℕ} (a : track n g.1.2 x.1.2) : track (n + ticks w) h.1.2 y.1.2 := by
  induction w generalizing n with
  | nil => cases go; exact a
  | cons f t ih =>
    obtain ⟨_,⟨ok,rfl⟩,rest⟩ := go
    have one := advance f a ok nf.1 (fun _ j => old (Finset.mem_union.mpr (Or.inl j)))
    rw [ticks,← Nat.add_assoc]
    exact ih rest nf.2 (fun _ j => old (Finset.mem_union.mpr (Or.inr j))) one

theorem five {x y : Room} (w : Word Fr gTwo gTwo)
    (go : Executes step w x y) (nf : noFirst w) (time : ticks w ≤ 9)
    (old : charge w ⊆ fiveKeys) (a : track 0 0 x.1.2) :
    linked y.1.2 := by
  obtain ⟨k,h,e,p,q,r,s,v⟩ := progress w go nf old a
  rw [v]
  exact factor k (by omega) e.symm _ _ _ _

theorem anyWriter {x y : Room} (w : Word Fr gTwo gTwo)
    (go : Executes step w x y) (nf : noFirst w) (time : ticks w ≤ 9)
    (old : charge w ⊆ fiveKeys) (F : JField) (eq : x.1.2 = madePairF hub false F) :
    linked y.1.2 := by
  apply five w go nf time old
  rw [eq]
  exact ⟨0,le_rfl,rfl,(F hub hub).1.y,(F hub hub).1.z,(F hub hub).2.r,(F hub hub).2.x,rfl⟩

end Seeker.Flanks201
