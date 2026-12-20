/-
APF Foundation Ledger — private research, Seeker 308
name: APFSeeker_the_whole_written_room_retains_only_a_function_of_the_literal_joint_sum
title: The source is held and both complete rooms forget disjoint companions while keeping the joint axis
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097.
statement: The source is held and both complete rooms forget disjoint companions while keeping the joint axis. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_changed_packing_executes_the_original_writer_and_keeper_with_the_full_three_key_bill
import Theorems.Thm_APFSeeker_the_only_remaining_comparison_after_disjoint_loss_and_a_common_half_turn_is_between_the_two_axes

set_option autoImplicit false

namespace Seeker.Persistence308
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFOne.ReturnTest APFOne.TurnWriter
open APFMark.Inside (Wire twoModulators runWire sideAt)
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)
open Seeker.Five097 (packed97 bits97 raw97 read97)
open Seeker.Groups097 (family97 group97 sum97)
open Seeker.Kin097 (testedAt97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Service097 (LocalWord)
open Seeker.Held094 (setWord94 setMemory94)
open Seeker.Families090 (cellTest90)
open Seeker.RingTest (state)
open Seeker.Five097
open Seeker.Groups097 (entry97 members97 phaseClass97 exactClass97 total97 companions97)
open Seeker.Original097 (joint97)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Note156 (numbers)

open APFOriented APFPaper5.K1.SideAndRing

theorem inputFamily (e : Bool) (x y : D) :
    let p := (start site e (canonical97 x y),flatFinish (memory x y))
    HeldEnd097.sourceFamily97 p = testedAt97 x y ∧
    (testedAt97 x y).length = 2 ∧
    (∀ z ∈ testedAt97 x y, ∀ k : Fin 2, held (z k)) ∧
    HeldEnd097.reading97 (testedAt97 x y) = joint97 x y ∧
    numN (tallyN (testedAt97 x y)) = sum97 x y := by
  intro p
  have h : HeldEnd097.sourceFamily97 p = testedAt97 x y := Ground098.sourceAt98 e x y
  have data := HeldEnd097.heldMembers97 p
  rw [h] at data
  refine ⟨h,data.1,data.2,rfl,?_⟩
  rw [Numbers098.familySum98]
  exact total97 x y

theorem readCode (x y : D) : read97 (memory x y) = code x y := by
  unfold memory
  generalize code x y = t
  obtain ⟨i,j,k⟩ := t
  cases i <;> cases j <;> cases k <;> rfl

theorem sumAxis (x y : D) :
    group97 y = true ↔ (sum97 x y 1).re = 0 := by
  exact (by decide +kernel : ∀ x y : D, group97 y = true ↔ (sum97 x y 1).re = 0) x y

theorem literal (x y u v : D) (h : sum97 x y = sum97 u v) : code x y = code u v := by
  rw [←total97,←total97,exactClass97] at h
  simp only [code,bits97,h.1,h.2]

theorem oriented (x y u v : D)
    (h : omult oppN (tallyN (testedAt97 x y)) = omult oppN (tallyN (testedAt97 u v))) :
    memory x y = memory u v := by
  have eq := (one_number_exactly_when_one_oriented_multiplicity _ _).mpr h
  rw [(inputFamily false x y).2.2.2.2,(inputFamily false u v).2.2.2.2] at eq
  exact congrArg raw97 (literal _ _ _ _ eq)

theorem boundaries (x y u v : D) :
    (flatWrite (memory x y) = flatWrite (memory u v) ↔ code x y = code u v) ∧
    (flatFinish (memory x y) = flatFinish (memory u v) ↔ code x y = code u v) := by
  have recover (h : memory x y = memory u v) :=
    (readCode x y).symm.trans ((congrArg read97 h).trans (readCode u v))
  constructor
  · exact ⟨fun e => recover (congrArg Prod.snd e),fun e => congrArg flatWrite (congrArg raw97 e)⟩
  · refine ⟨fun e => ?_,fun e => congrArg flatFinish (congrArg raw97 e)⟩
    have eq (l : Fin 18) : (memory x y).2 l = (memory u v).2 l :=
      (Service097.off97 _ l).symm.trans
        ((congrArg (fun z : Room => z.2.2 l) e).trans (Service097.off97 _ l))
    exact recover (Prod.ext rfl (funext eq))

theorem disjointLoss :
    companions (fun x y => (flatWrite (memory x y),flatFinish (memory x y))) := by
  intro x y
  have eq := literal
  obtain ⟨_,e,disj⟩ := companions97 x y
  rw [total97,total97] at e
  exact ⟨rev x,y,Prod.ext ((boundaries ..).1.mpr (eq _ _ _ _ e))
    ((boundaries ..).2.mpr (eq _ _ _ _ e)),disj⟩

end Seeker.Persistence308
