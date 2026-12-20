/-
APF Foundation Ledger — private research, Seeker 308
name: APFSeeker_disjoint_members_in_one_joint_class_leave_only_two_possible_companions
title: The actual held entries restrict every disjoint companion
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097.
statement: The actual held entries restrict every disjoint companion. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TwoWaysToKeepAJointReadingOnTheOriginalReceiver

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

theorem negatives (x y : D) (h : group97 x = false) (p : Bool) :
    entry97 (rev x) (rev y) p = -entry97 x y p := by
  exact (by decide +kernel : ∀ x y : D, group97 x = false → ∀ p : Bool,
    entry97 (rev x) (rev y) p = -entry97 x y p) x y h p

private theorem alternatives (x y u v : D) (g : group97 x = group97 u)
    (t : group97 x = false ∨ y = v) :
    (u = rev x ∧ v = y) ∨ (group97 x = false ∧ u = x ∧ v = rev y) ∨
    ∃ p q : Bool, entry97 x y p = entry97 u v q ∨ -entry97 x y p = entry97 u v q := by
  exact (by decide +kernel : ∀ x y u v : D, group97 x = group97 u →
    (group97 x = false ∨ y = v) →
    (u = rev x ∧ v = y) ∨ (group97 x = false ∧ u = x ∧ v = rev y) ∨
    ∃ p q : Bool, entry97 x y p = entry97 u v q ∨ -entry97 x y p = entry97 u v q) x y u v g t

private theorem occurs (x y : D) (p : Bool) : entry97 x y p ∈ numbers (family97 x y) := by
  rw [members97]
  cases p <;> simp

theorem companionChoice (x y u v : D) (j : joint97 x y = joint97 u v)
    (loss : ∀ r ∈ numbers (family97 x y), ∀ t ∈ numbers (family97 u v),
      ∀ k : GaussianInt, k • r ≠ t) :
    (u = rev x ∧ v = y) ∨ (group97 x = false ∧ u = x ∧ v = rev y) := by
  obtain ⟨g,t⟩ := (phaseClass97 _ _ _ _).mp j
  rcases alternatives x y u v g t with h | h | ⟨p,q,e⟩
  · exact Or.inl h
  · exact Or.inr h
  · have bad := loss _ (occurs x y p) _ (occurs u v q)
    rcases e with e | e
    · exact (bad 1 ((one_smul _ _).trans e)).elim
    · exact (bad (-1) ((neg_one_smul _ _).trans e)).elim

end Seeker.Persistence308
