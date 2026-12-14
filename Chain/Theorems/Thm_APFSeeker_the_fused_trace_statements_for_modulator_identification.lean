/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_the_fused_trace_statements_for_modulator_identification
title: Fused trace in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, FusedTrace150.lean and its original source and build records.
statement: Establishes fused trace results for modulator identification, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheFusedTraceForModulatorIdentification

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open Seeker.Dispatch (Room keys)

open Seeker.Domain089 (context89)

open Seeker.Interface149 (Phase input eight)

open Seeker.Split150 (feedback tick)

open Seeker.Trace150 (LocalWord cut expected gates)

open Seeker.FusedTap150 (observe gateMask port)

namespace Seeker.FusedTrace150

theorem samePort (k : Fin 2) (i : Fin 8) : port k i = Timed150.j k i := by
  fin_cases k <;> apply Fin.ext <;> simp [port,Timed150.j] <;> omega

theorem vectorIff (k : Fin 2) (s : Room) (p : Phase)
    (hp : context89 s.2 k = (input p,eight p)) (n : Nat) (bits : Fin 8 → Bool) (z : Room) :
    Executes step (offered k bits) (cut k s n) z ↔ bits = expected p (n+1) ∧ z = cut k s (n+1) := by
  change Executes step (observe k _ _) _ _ ↔ _
  rw [FusedTap150.vector]
  constructor
  · rintro ⟨yes,hz⟩
    refine ⟨funext (fun g => ?_),hz⟩
    have hg := yes g (by simp [gates])
    rw [samePort] at hg
    exact hg.symm.trans (Trace150.readsAtCut k s p hp (n+1) g)
  · rintro ⟨hbits,hz⟩
    subst bits
    refine ⟨fun g _ => ?_,hz⟩
    rw [samePort]
    exact Trace150.readsAtCut k s p hp (n+1) g

theorem traceRuns (k : Fin 2) (s : Room) (p : Phase)
    (hp : context89 s.2 k = (input p,eight p)) (n : Nat) :
    Executes step (trace k p n) s (cut k s n) := by
  induction n with
  | zero => exact ⟨_,⟨trivial,rfl⟩,rfl⟩
  | succ n ih =>
    exact (executes_append step _ _ _ _).2 ⟨_,ih,(vectorIff k s p hp n _ _).2 ⟨rfl,rfl⟩⟩

theorem traceCost (k : Fin 2) (p : Phase) (n : Nat) : charge (trace k p n) ⊆ keys := by
  induction n with
  | zero =>
    change keptFrag _ _ _ (feedback k) ∪ ∅ ⊆ _
    rw [Finset.union_empty,Split150.keptFeedback,← Knock132.nativeCharge]
    exact Knock132.nativeCost k
  | succ n ih =>
    change charge ((trace k p n).append _) ⊆ _
    rw [charge_append]
    exact Finset.union_subset ih (FusedTap150.cost ..)

theorem five (k : Fin 2) (s : Room) (p : Phase)
    (hp : context89 s.2 k = (input p,eight p)) :
    Executes step (trace k p 5) s (cut k s 5) ∧ charge (trace k p 5) ⊆ keys ∧
    ∀ (t : Fin 5) (bits : Fin 8 → Bool) (z : Room),
      Executes step (offered k bits) (cut k s t.val) z ↔
        bits = expected p (t.val+1) ∧ z = cut k s (t.val+1) :=
  ⟨traceRuns k s p hp _,traceCost k p _,fun t bits z => vectorIff k s p hp t.val bits z⟩

end Seeker.FusedTrace150
