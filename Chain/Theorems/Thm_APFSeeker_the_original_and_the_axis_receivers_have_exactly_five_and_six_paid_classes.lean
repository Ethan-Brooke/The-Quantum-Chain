/-
APF Foundation Ledger — private research, Seeker 308
name: APFSeeker_the_original_and_the_axis_receivers_have_exactly_five_and_six_paid_classes
title: The paid domains coincide precisely on the displayed codes for both choices of packing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097.
statement: The paid domains coincide precisely on the displayed codes for both choices of packing. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_paid_futures_after_the_original_service_agree_exactly_on_the_eighteen_mark_values
import Theorems.Thm_APFSeeker_the_whole_written_room_retains_only_a_function_of_the_literal_joint_sum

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

theorem test (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (e : Bool) (m : Memory)
    (x y : D) (j : Fin 18) :
    let w := (history x y).append (cellTest90 j)
    let s := start site e m
    charge w = keys ∧ (∀ ε, bill86 ε w = 3*ε) ∧
    (InClass C gTwo s ⟨gTwo,w⟩ ↔ value ((memory x y).2 j) = true) ∧
    (value ((memory x y).2 j) = true → ∃ z, Executes step w s z ∧ satisfies C hr z ∧
      ∀ (k : Ctx) (q : Word Fr gTwo k), paidFuture C s w k q ↔
        (∃ r, Executes step q z r) ∧
          calibration gTwo (keys ∪ resource gTwo ⟨k,q⟩) ≤ cap C gTwo) := by
  obtain ⟨_,_,_,_,_,run,_,task,cost,_⟩ := whole C hc hr e m x y
  obtain ⟨price,amount,iff,ok⟩ := Service097.checked97 C hc hr _ _ _ j run cost task
  refine ⟨price,amount,iff,?_⟩
  intro pos
  obtain ⟨z,exec,met⟩ := ok pos
  exact ⟨z,exec,met,spent exec price⟩

theorem axisProfile (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) (x y u v : D) :
    let s := start site e m
    paidFuture C s (history x y) = paidFuture C s (history u v) ↔ code x y = code u v := by
  intro s
  obtain ⟨_,_,_,_,_,left,_,task,cost,_⟩ := whole C hc hr e m x y
  obtain ⟨_,_,_,_,_,right,_,met,price,_⟩ := whole C hc hr e m u v
  constructor
  · intro same
    have cell := (allFutures C hc hr left right cost price task met).mp same
    exact (readCode x y).symm.trans
      ((congrArg₂ Prod.mk (cell 4) (congrArg₂ Prod.mk (cell 13) (cell 17))).trans (readCode u v))
  · intro same
    rw [((boundaries x y u v).2.mpr same)] at left
    exact sameEnd left right cost price

theorem originalProfile (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) (x y u v : D) :
    let s := start site e m
    paidFuture C s (Chain097.history97 x y) = paidFuture C s (Chain097.history97 u v) ↔
      joint97 x y = joint97 u v := by
  intro s
  obtain ⟨_,_,left,_,task,cost,_⟩ := Chain097.physical97 C hc hr e m x y
  obtain ⟨_,_,right,_,met,price,_⟩ := Chain097.physical97 C hc hr e m u v
  constructor
  · intro same
    have cell := (allFutures C hc hr left right cost price task met).mp same
    have eq : bits97 x y = bits97 u v := (packedBits97 x y).symm.trans
      ((congrArg₂ Prod.mk (cell 4) (congrArg₂ Prod.mk (cell 13) (cell 17))).trans
        (packedBits97 u v))
    exact (packedClass97 ..).mp (congrArg raw97 eq)
  · intro same
    rw [(Original097.boundary97 x y u v).2.mpr same] at left
    exact sameEnd left right cost price

theorem jointOfCode (x y u v : D) (eq : code x y = code u v) :
    joint97 x y = joint97 u v := by
  apply (phaseClass97 ..).mpr
  exact (by decide +kernel : ∀ x y u v : D, code x y = code u v →
    group97 x = group97 u ∧ (group97 x = false ∨ y = v)) x y u v eq

end Seeker.Persistence308
