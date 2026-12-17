/-
APF Foundation Ledger — private research, Seeker 196
name: APFSeeker_one_native_test_checks_both_banks_and_restores_the_whole_room
title: A single eight-sign test at the reached memory
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, native Trial150, Sib 495 Part 10 and record 155. Supplied original receiver.
status: Proved for private research on the stated readings.
statement: The joint calibrated check succeeds exactly on a match of every selected gate. Success restores the literal room with the complete bill.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No independent receiver creation.
-/
import Theorems.Thm_APFSeeker_the_receiver_routes_eight_forms_and_switches_the_original_output_twice

set_option autoImplicit false

namespace Seeker.Relay196

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFMark.Inside (twoModulators numOfTwo signZ firstOf secondOf readsCell Wire)
open APFPaper6.TurnRule3 (Num4)
open APFPaper6.MarkWorld (relay)
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89)
open Seeker.Interface149 (input eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Frame194 (Pair paired reading served)

theorem verifyIff (s : Room) (p : Pattern) (m : Form) (hm : s.2.1 0 = m) (y : Room) :
    Executes step (verify p m) s y ↔ matchAt s p ∧ y = s := by
  rw [verify, executes_append]
  constructor
  · rintro ⟨z,left,right⟩
    obtain ⟨h0,rfl⟩ := (Trace150.scanIff _ _ _ _ hm _ _).mp left
    obtain ⟨h1,e⟩ := (Trace150.scanIff _ _ _ _ hm _ _).mp right
    refine ⟨?_,e⟩
    intro k
    fin_cases k
    · exact h0
    · exact h1
  · rintro ⟨both,eq⟩
    subst y
    exact ⟨s,(Trace150.scanIff _ _ _ _ hm _ _).mpr ⟨both 0,rfl⟩,
      (Trace150.scanIff _ _ _ _ hm _ _).mpr ⟨both 1,rfl⟩⟩

theorem verifyCost (p : Pattern) (m : Form) : charge (verify p m) ⊆ keys := by
  rw [verify,charge_append]
  exact Finset.union_subset (Trace150.scanCost _ _ _ _) (Trace150.scanCost _ _ _ _)

theorem sameMembers {s t : Room} {p : Pattern} (h : matchAt s p) (k : matchAt t p) :
    members s = members t := by
  have eq (i : Fin 2) (j : Fin 8) (jmem : j ∈ pins) :=
    congrArg signZ ((h i j jmem).trans (k i j jmem).symm)
  have front : reading s = reading t := Num4.ext
    (eq 0 3 (by decide)) (eq 0 7 (by decide)) (eq 1 3 (by decide)) (eq 1 7 (by decide))
  have other : backSigns s = backSigns t := Num4.ext
    (eq 0 2 (by decide)) (eq 0 6 (by decide)) (eq 1 2 (by decide)) (eq 1 6 (by decide))
  rw [members,members,front,other]

theorem exactSignals (s : Room) : matchAt s (signals s) := fun _ _ _ => rfl

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem checked (h : Complete C hr b w s) (m : Form) (hm : s.2.1 0 = m) (p : Pattern) :
    (InClass C gTwo (launch b) ⟨gTwo,w.append (verify p m)⟩ ↔ matchAt s p) ∧
    (matchAt s p → Complete C hr b (w.append (verify p m)) s) := by
  have run (e : matchAt s p) := (verifyIff s p m hm s).mpr ⟨e,rfl⟩
  have good (e : matchAt s p) := addRun C hr b _ _ _ _ h (run e) (verifyCost p m) h.2.2.1
  refine ⟨⟨?_,fun e => (good e).2.1⟩,good⟩
  intro yes
  obtain ⟨⟨y,exec⟩,_⟩ := (h.2.2.2.2.2 (verify p m)).mp yes
  exact ((verifyIff s p m hm y).mp exec).1

theorem checkedAfter (h : served C hr b w s a) (m : Form) (hm : s.2.1 0 = m) (p : Pattern) :
    (InClass C gTwo (launch b) ⟨gTwo,w.append (tested p m)⟩ ↔ matchAt (bank s) p) ∧
    (matchAt (bank s) p → Complete C hr b (w.append (tested p m)) (bank s)) := by
  have e : (bank s).2.1 0 = m := by
    change (after 1 s).2.1 0 = m
    rw [Prepare150.ownAfter]
    exact hm
  simpa only [tested,Word.append_assoc] using checked (presentPaid h).2 m e p

end Seeker.Relay196
