/-
APF Foundation Ledger — private research, Seeker 198
name: APFSeeker_the_feedback_lap_and_its_bypass_each_reuse_original_mark_addresses
title: The feedback lap retains both native mark keys and the bypass retains the second
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 501, Seeker 197, the native B06 kept fragment, E4 wires and typed execution.
statement: The feedback lap retains both native mark keys and the bypass retains the second. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_WhatTheRelayKeepsAndAnOptionalDisplayOfBothOpenings

set_option autoImplicit false

namespace Seeker.Kept198

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFMark.Inside (twoModulators signZ Wire runWire drawCell)
open APFPaper6.TurnRule3 (Num4 weight)
open APFPaper6.MarkWorld (relay SideOpen partOn)
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89)
open Seeker.Interface149 (input eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Frame194 (Pair paired reading served vector)
open Seeker.Relay196 (bank members present reopened recoverWire)
open APFSib.Undoing (famSum)
open APFOne.RelativeRead (eqE)
open Seeker.Split150 (tick)

open Seeker.Drive197
open Seeker.Relay196 (send tap storeWord recoverWord)
open Seeker.Cells151 (residual readCell bit)

theorem zero (f : W)
    (same : ∀ (z : APFMark.Inside.St twoModulators) i,
      APFMark.Inside.sideAt twoModulators.dims twoModulators.content i
        (runWire twoModulators.dims f z) =
      APFMark.Inside.sideAt twoModulators.dims twoModulators.content i z) :
    charge (word f) = ∅ := by
  have e : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators f) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨z,h⟩ := (APFMark.Words.what_a_wire_keeps _ _ _).mp hi
    exact h (same z i)
  change (APFMark.Words.keptFrag _ _ _ (.wire twoModulators f)).map (inrE gTwo) ∪ ∅ = _
  rw [e,Finset.map_empty,Finset.union_empty]

theorem loadKeys : charge loadWord = contacts := by
  have e : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators loadWire) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    apply (APFMark.Words.what_a_wire_keeps _ _ _).mpr
    refine ⟨(fun _ => Form.blank,fun _ => Form.blank),?_⟩
    fin_cases i <;> exact Bool.false_ne_true
  change (APFMark.Words.keptFrag _ _ _ (.wire twoModulators loadWire)).map (inrE gTwo) ∪ ∅ = _
  rw [e,Finset.union_empty]
  rfl

theorem presentKeys : charge present = {inrE gTwo 1} := by
  have a : charge (send tap) = ∅ :=
    zero (Relay196.route tap) (by intro z i; fin_cases i <;> rfl)
  have b : charge (send Relay196.flip) = ∅ :=
    zero (Relay196.route Relay196.flip) (by intro z i; fin_cases i <;> rfl)
  simp only [present,storeWord,charge_append,a,b,Knock132.nativeCharge,Finset.union_empty]
  rfl

theorem responseKeys : charge respond = contacts := by
  simp only [respond,charge_append,loadKeys,fourCharge,Finset.union_empty]

theorem regularKeys : charge lap = contacts := by
  rw [lap,charge_append,presentKeys,responseKeys]
  apply Finset.union_eq_right.mpr
  exact Finset.singleton_subset_iff.mpr (Finset.mem_map.mpr ⟨1,Finset.mem_univ _,rfl⟩)

theorem alternateKeys : charge bypass = {inrE gTwo 1} := by
  have e : charge recoverWord = ∅ :=
    zero recoverWire (by intro z i; fin_cases i <;> rfl)
  simp only [bypass,charge_append,presentKeys,e,fourCharge,Finset.union_empty]

theorem prices (ε : NNReal) :
    Price086.bill86 ε lap = 2 * ε ∧ Price086.bill86 ε bypass = ε := by
  have card : contacts.card = 2 := by
    rw [contacts,Finset.card_map,Finset.card_univ]
    exact Fintype.card_fin 2
  simp only [Price086.bill86,regularKeys,alternateKeys,calibration,card,
    Finset.card_singleton,Nat.cast_one,Nat.cast_ofNat,one_mul,mul_comm ε,and_self]

end Seeker.Kept198
