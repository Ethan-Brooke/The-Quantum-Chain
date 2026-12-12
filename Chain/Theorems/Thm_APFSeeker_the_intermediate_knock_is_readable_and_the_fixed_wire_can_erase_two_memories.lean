/-
APF Foundation Ledger — theorem packet for the existing trial.
name: APFSeeker_the_intermediate_knock_is_readable_and_the_fixed_wire_can_erase_two_memories
title: The intermediate mark is visible and a fixed wire can erase a distinction
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The two endpoint scope statements in Endpoints105 and typed end version 2.
status: Restatement in the original context of record 161.
statement: An original read sees the intermediate knock. A common later word cannot restore two distinct incoming memories after the prescribed overwrite.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_known_memory_wire_executes_the_native_turn_exactly_on_its_prescribed_memory

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)
open Seeker.Pair083 (reached83)
open Seeker.Compensated105

namespace Seeker.Endpoints105

/-- The intermediate record remains visible at every raw room, inside the same resource set. -/
theorem intermediate (C : NNReal) (x : Room) :
    (InClass C gTwo x ⟨gTwo,cellTest90 0⟩ ↔ ¬InClass C gTwo (act knock x) ⟨gTwo,cellTest90 0⟩) ∧
    charge (cellTest90 0) ⊆ keys := by
  refine ⟨?_,cellTestKeys90 0⟩
  have bit : LawsOfForm.value ((act knock x).2.2 0) = !(LawsOfForm.value (x.2.2 0)) :=
    rfl
  exact (cellTestRuns90 C x 0).trans (((by decide : ∀ b : Bool, b = true ↔ ¬(!b) = true) _).trans
    (not_congr ((cellTestRuns90 C (act knock x) 0).trans (congrArg (fun v => v = true) bit).to_iff).symm))

/-- Two different raw memories at the same grid collapse to one room under the
fixed compensated word. No single subsequent deterministic word recovers both. -/
theorem erasure (G : APFPaper6.TiedGrid.St) (m a b : Memory) (hne : a ≠ b)
    (w : Word Fr gTwo gTwo) :
    ¬ ((∃ za : Room, Executes step ((turnFixed m).append w) (G,a) za ∧ za.2 = a) ∧
       (∃ zb : Room, Executes step ((turnFixed m).append w) (G,b) zb ∧ zb.2 = b)) := by
  rintro ⟨⟨za,pa,ha⟩,⟨zb,pb,hb⟩⟩
  let z : Room := ((G.1,APFOne.turnField G.2),m)
  have cut (n : Memory) : Executes step (turnFixed m) (G,n) z :=
    ⟨act knock (G,n),⟨trivial,rfl⟩,(writesFixed m _).1⟩
  have tail {n : Memory} {y : Room} (h : Executes step ((turnFixed m).append w) (G,n) y) :
      Executes step w z y := by
    obtain ⟨v,hv,last⟩ := (executes_append step _ _ _ _).1 h
    exact ((reached83 _ hv).symm.trans (reached83 _ (cut n))) ▸ last
  exact hne (ha.symm.trans ((congrArg Prod.snd
    ((reached83 _ (tail pa)).symm.trans (reached83 _ (tail pb)))).trans hb))

end Seeker.Endpoints105
