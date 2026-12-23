/-
APF Foundation Ledger — private research, Seeker 317
name: APFSeeker_the_raw_meeting_gives_two_live_outputs_only_when_just_one_bank_turns
title: The common control has one live port while the relative double turn leaves both live
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 231 and 231A, 232, 233, 261, 307, Sib 626 and master 36ec144.
statement: The common control has one live port while the relative double turn leaves both live. The original world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_banks_display_the_original_raw_array_and_its_double_knock_on_every_held_input
import Theorems.Thm_APFSeeker_one_fixed_receiver_wire_computes_both_signed_ports_even_on_unrelated_bank_data
import Theorems.Thm_APFSeeker_both_output_flags_are_computed_by_the_original_marks_and_the_signed_data_survive

import Theorems.Thm_APFSeeker_the_double_knock_reverses_one_reading_and_fixes_the_other_on_the_same_raw_pair

set_option autoImplicit false

namespace Seeker.Meet317

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open APFMark.Inside (signZ drawCell knockFirstWire knockSecondWire)
open Seeker.Test231

theorem outputs (a b : Bool) (s : Room) (h : ∀ j, held (context89 s.2 j)) :
    let A := joint s.2
    port (marked a b s) false = rot a A + rot b A ∧
    port (marked a b s) true = rot a A - rot b A := by
  obtain ⟨f,g⟩ := together a b s h
  obtain ⟨p,q⟩ := addSub (banks a b s)
  rw [f,g] at p q
  exact ⟨(keptPort _ _).trans p,(keptPort _ _).trans q⟩

theorem answers (a b : Bool) (s : Room) (h : ∀ j, held (context89 s.2 j)) :
    lit (marked a b s) false = true ∧ lit (marked a b s) true = decide (a ≠ b) := by
  have rule (d : Bool) :
      lit (marked a b s) d = false ↔ port (marked a b s) d = 0 :=
    (noSignal (output a b s) d).trans (by rw [marked,keptPort])
  obtain ⟨u,v⟩ := outputs a b s h
  have l := rule false
  have r := rule true
  rw [u] at l
  rw [v] at r
  have pos : rot a (joint s.2) + rot b (joint s.2) ≠ 0 := by
    rw [raw]
    generalize signAt s 0 = m
    generalize signAt s 1 = n
    rcases m with ⟨p,q⟩
    rcases n with ⟨c,d⟩
    cases a <;> cases b <;> cases p <;> cases q <;> cases c <;> cases d <;> decide
  have ne := (bothLive s.2).2.2.1
  constructor
  · exact Bool.eq_true_of_not_eq_false (fun e => pos (l.mp e))
  · rw [sub_eq_zero] at r
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have nn : lit (marked a b s) true = true ↔ ¬ lit (marked a b s) true = false := by
      cases lit (marked a b s) true <;> decide
    rw [nn,r]
    cases a <;> cases b <;> simp [rot,ne,Ne.symm ne]

end Seeker.Meet317
