/-
APF Foundation Ledger — private research, Seeker 201
name: APFSeeker_every_executed_pair_making_on_the_five_old_keys_restarts_the_opposed_diagonal_flight
title: An old-key pair projection can restart the second way only at the same hub on the opposed side
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 138, the original grid, opposed-pair writer and native clock.
statement: An old-key pair projection can restart the second way only at the same hub on the opposed side. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoIncomingRowsAndTheCostOfChangingOneOfThem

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

theorem oldEntries {k : TiedGrid.Rc} (h : (Sum.inl k : Rec gTwo) ∈ fiveKeys) :
    ∃ p, k = pairKey p := by
  rw [fiveKeys,show keys = resource gTwo (pKeepTwo site).val from rfl,
    ServingMotion.original_records] at h
  simp [Finset.mem_map,extra,inlE,inrE,pairKey] at h
  rcases h with e|e|e
  · exact ⟨hub,e⟩
  · exact ⟨north,e⟩
  · exact ⟨site,e⟩

theorem onlyPair {k : GCtx} {p : V3} {u : Bool}
    (h : (Sum.inl (TiedGrid.pairRec k p u) : Rec gTwo) ∈ fiveKeys) :
    u = false ∧ k.2 = 0 := by
  obtain ⟨q,e⟩ := oldEntries h
  simp only [TiedGrid.pairRec,pairKey,Sum.inr.injEq,Prod.mk.injEq] at e
  exact ⟨e.2.2.2,e.2.2.1⟩

theorem noWay (w : Bool) (k : GCtx) (p : V3) (u : Bool) :
    (Sum.inl (TiedGrid.wayRec w k p u) : Rec gTwo) ∉ fiveKeys := by
  intro h
  obtain ⟨_,e⟩ := oldEntries h
  nomatch e

theorem elsewhere (m : ℕ) (J : Joint2) {p : V3} (e : p ≠ hub) :
    ∀ q, move m (seed J) p q = zeroJ := by
  induction m with
  | zero => intro q; simp [move,seed,onlyAtJ,e]
  | succ n ih =>
    intro q
    simp only [move,tickSecond,MarkGrid.tickField,ih]
    rfl

theorem restart {n : ℕ} {k : GCtx} {p : V3} {u : Bool} {F : JField}
    (h : track n k.2 F) (hit : TwoWaysGrid.openPairAt p u F)
    (paid : (Sum.inl (TiedGrid.pairRec k p u) : Rec gTwo) ∈ fiveKeys) :
    track n k.2 (madePairF p u F) := by
  obtain ⟨m,_,_,a,b,c,d,rfl⟩ := h
  obtain ⟨rfl,clock⟩ := onlyPair paid
  have eq : p = hub := by
    by_contra ne
    apply hit
    rw [elsewhere m _ ne]
    rfl
  subst p
  let j := move m (seed (atom a b c d)) hub hub
  exact ⟨0,Nat.zero_le _,clock,j.1.y,j.1.z,j.2.r,j.2.x,rfl⟩

theorem tickTrack {n : ℕ} {k : Fin 3} {F : JField} (h : track n k F) :
    track (n+1) (k+1) (tickSecond (k+1) F) := by
  obtain ⟨m,e,rfl,a,b,c,d,rfl⟩ := h
  refine ⟨m+1,Nat.succ_le_succ e,?_,a,b,c,d,rfl⟩
  apply Fin.ext
  change (m % 3 + 1) % 3 = (m+1) % 3
  omega

end Seeker.Flanks201
