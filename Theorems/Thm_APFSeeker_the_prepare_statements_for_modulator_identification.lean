/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_the_prepare_statements_for_modulator_identification
title: Prepare in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, Prepare150.lean and its original source and build records.
statement: A finite list of at most three installed knocks reaches phase zero from every held start.
-/
import Definitions.Def_APFSeeker_ThePrepareForModulatorIdentification

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open APFOccupant.AnyRings APFOccupant.RingWords APFPaper5.K1.SideAndRing

open Seeker.Dispatch (Room keys)

open Seeker.Domain089 (context89)

open Seeker.Knock132 (nativeWord after afterMem)

open Seeker.Interface149 (Phase input eight)

open Seeker.Return (satisfies)

namespace Seeker.Prepare150

theorem runs (k : Fin 2) (s : Room) (n : Nat) :
    Executes step (knocks k n) s (reached k n s) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (executes_append step _ _ _ _).2 ⟨_,ih,Knock132.nativeRuns _ _⟩

theorem cost (k : Fin 2) (n : Nat) : charge (knocks k n) ⊆ keys := by
  induction n with
  | zero => exact Finset.empty_subset _
  | succ n ih =>
    change charge ((knocks k n).append _) ⊆ _
    rw [charge_append]
    exact Finset.union_subset ih (Knock132.nativeCost k)

theorem ownAfter (k : Fin 2) (s : Room) : (after k s).2.1 = s.2.1 := by
  have h := APFSib.OriginalReEntry.each_knock_keeps_the_own_cells s.2
  fin_cases k
  · exact h.1
  · exact h.2

theorem own (k : Fin 2) (n : Nat) (s : Room) : (reached k n s).2.1 = s.2.1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (ownAfter k _).trans ih

theorem task (C : NNReal) (hr : Respects C) (k : Fin 2) (n : Nat) (s : Room)
    (drawn : ∀ i, LawsOfForm.value (s.2.1 i) = true)
    (served : satisfies C hr s) : satisfies C hr (reached k n s) := by
  induction n with
  | zero => exact served
  | succ n ih => exact Knock132.keepTask C hr k _ (fun i => by rw [own]; exact drawn i) ih

theorem phaseStep : ∀ p : Phase, knock (input p,eight p) = (input (p+1),eight (p+1)) := by
  decide +kernel

theorem advance (k : Fin 2) (s : Room) (p : Phase) (h : atPhase k s p) :
    atPhase k (after k s) (p+1) := by
  change context89 (afterMem k s.2) k = _
  rw [Knock132.contextAction]
  simp only [knockAtCtx, Function.update_self]
  rw [show context89 s.2 k = _ from h]
  exact phaseStep p

theorem go (k : Fin 2) (s : Room) (p : Phase) (h : atPhase k s p) (n : Nat) :
    atPhase k (reached k n s) (nextPhase p n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact advance k _ _ ih

theorem phaseExists (k : Fin 2) (s : Room) (fixed : held (context89 s.2 k)) :
    ∃ p, atPhase k s p := by
  obtain ⟨p,hi,hs⟩ := (Interface149.eightAll _ _).mp fixed
  exact ⟨p,Prod.ext hi.symm hs.symm⟩

/-- A finite list of at most three installed knocks reaches phase zero from every held start. -/
theorem phaseZero (k : Fin 2) (s : Room) (fixed : held (context89 s.2 k)) :
    ∃ n : Fin 4, atPhase k (reached k n.val s) 0 := by
  obtain ⟨p,h⟩ := phaseExists k s fixed
  let n : Fin 4 := -p
  have eq : ∀ p : Phase, nextPhase p (-p).val = 0 := by decide +kernel
  exact ⟨n, (eq p) ▸ go k s p h n.val⟩

end Seeker.Prepare150
