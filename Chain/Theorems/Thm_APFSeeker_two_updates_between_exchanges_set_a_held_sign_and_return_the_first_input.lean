/-
APF Foundation Ledger — private research, Seeker 301
name: APFSeeker_two_updates_between_exchanges_set_a_held_sign_and_return_the_first_input
title: When a temporary exchange lasts long enough to retain a bit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B02 and B06, master 032eba81 and Seeker 300.
statement: Two or more updates suffice in this word. Zero forgets the bit. One sends the early alternative to a two-cycle.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_internal_exchange_and_ordinary_ring_updates_retain_every_original_service_obligation

set_option autoImplicit false

namespace Seeker.Latch301
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Domain089 (context89)
open Seeker.Prepare150 (reached)
open Seeker.Time185 (startLeg)
open Seeker.Origin188
open APFOne.ReturnTest APFOne.TurnWriter
open Seeker.Timing299
open APFPaper5.K2 (heldFamily recordedClass)

open Seeker.Record300
open APFMark.Inside (twoModulators Wire)
open APFPaper5.K1.SideAndRing (held)
open Seeker.Split150 (tick)
open APFSib.E4Ring (ofCode)
open Seeker.Interface149 (input eight)
open Seeker.Prepare150 (nextPhase atPhase knocks)

variable {C : NNReal} {n : Fin 4}

theorem joined (x : Reading) (u v : List Bool) :
    trajectory x (u ++ v) = trajectory (trajectory x u) v := by
  exact List.foldl_append

theorem still (x : Reading) (h : transition x false = x) (m : Nat) :
    trajectory x (quiet m) = x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [quiet,List.replicate_succ]
    change trajectory (transition x false) (quiet m) = x
    rw [h,ih]

theorem arrival (v : Bool) : circuit (cutAt v) = ofCode (if v then 150 else 148) := by
  cases v
  · exact codes.2.2.1
  · exact codes.2.1

theorem signs (v : Bool) :
    transition (fieldAt (pole v)) false = fieldAt (pole v) ∧
    (fieldAt (pole v)).1 = false ∧ (fieldAt (pole v)).2 1 = false ∧
    (fieldAt (pole v)).2 3 = v ∧ (fieldAt (pole v)).2 7 = !v := by
  cases v <;> exact ⟨Prod.ext rfl (funext (by decide +kernel)),rfl,rfl,rfl,rfl⟩

theorem exchanged (v : Bool) :
    trajectory (circuit (cutAt v)) [true] = (v,(ofCode 148).2) ∧
    trajectory (circuit (cutAt v)) (transfer 2) = ofCode (if v then 166 else 148) := by
  rw [arrival]
  cases v <;> exact ⟨Prod.ext rfl (funext (by decide +kernel)),
    Prod.ext rfl (funext (by decide +kernel))⟩

theorem longDrive (v : Bool) (t : Nat) :
    trajectory (circuit (cutAt v)) (transfer (4+t)) =
      trajectory (circuit (cutAt v)) (transfer 4) := by
  let z := ofCode (if v then 356 else 148)
  have eq : trajectory (circuit (cutAt v)) ([true] ++ quiet 4) = z := by
    rw [arrival]
    dsimp only [z]
    cases v <;> exact Prod.ext rfl (funext (by decide +kernel))
  have fixed : transition z false = z := by
    dsimp only [z]
    cases v <;> exact Prod.ext rfl (funext (by decide +kernel))
  have split : transfer (4+t) = (([true] ++ quiet 4) ++ quiet t) ++ [true] := by
    simp only [transfer,quiet,List.replicate_add,List.append_assoc]
  rw [split,joined,joined,eq,still z fixed t,transfer,joined _ ([true] ++ quiet 4),eq]

theorem retained (v : Bool) (k m : Nat) (hk : 2 ≤ k) :
    trajectory (circuit (cutAt v)) (storeBit k m) = fieldAt (pole v) := by
  have arrive : trajectory (circuit (cutAt v)) (transfer k ++ quiet 5) = fieldAt (pole v) := by
    rcases (show k = 2 ∨ k = 3 ∨ ∃ t, k = 4+t by
      by_cases h : k < 4
      · rcases (show k = 2 ∨ k = 3 by omega) with h2|h3
        · exact Or.inl h2
        · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr ⟨k-4,by omega⟩)) with rfl | rfl | ⟨t,rfl⟩
    · rw [joined,(exchanged v).2]
      cases v <;> exact Prod.ext rfl (funext (by decide +kernel))
    · rw [arrival]
      cases v <;> exact Prod.ext rfl (funext (by decide +kernel))
    · rw [joined,longDrive,arrival]
      cases v <;> exact Prod.ext rfl (funext (by decide +kernel))
  rw [storeBit,joined,arrive,still _ (signs v).1]

theorem shortDrive :
    (∀ v, trajectory (circuit (cutAt v)) (storeBit 0 0) = ofCode 148) ∧
    trajectory (circuit (cutAt true)) (storeBit 1 0) = ofCode 255 ∧
    transition (ofCode 255) false = ofCode 0 ∧
    transition (ofCode 0) false = ofCode 255 := by
  refine ⟨?_,?_,Prod.ext rfl (funext (by decide +kernel)),Prod.ext rfl (funext (by decide +kernel))⟩
  · intro v
    rw [arrival]
    cases v <;> exact Prod.ext rfl (funext (by decide +kernel))
  · rw [arrival]
    exact Prod.ext rfl (funext (by decide +kernel))

theorem threshold (k : Nat) :
    (∀ v m, trajectory (circuit (cutAt v)) (storeBit k m) = fieldAt (pole v)) ↔ 2 ≤ k := by
  refine ⟨fun h => ?_,fun hk v m => retained v k m hk⟩
  by_contra small
  have e := h true 0
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · rw [shortDrive.1] at e
    exact Bool.false_ne_true (congrFun (congrArg Prod.snd e) 3)
  · rw [shortDrive.2.1] at e
    exact Bool.false_ne_true (congrFun (congrArg Prod.snd e) 1).symm

end Seeker.Latch301
