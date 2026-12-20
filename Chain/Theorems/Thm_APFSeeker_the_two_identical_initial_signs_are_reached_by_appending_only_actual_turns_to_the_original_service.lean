/-
APF Foundation Ledger — private research, Seeker 312
name: APFSeeker_the_two_identical_initial_signs_are_reached_by_appending_only_actual_turns_to_the_original_service
title: The matching sign preparation literally extends the original service by at most three turns on each ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, master 35114ec.
statement: The matching sign preparation literally extends the original service by at most three turns on each ring. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_equal_remaining_profiles_on_one_served_grid_give_the_same_full_object_and_every_physical_reading

set_option autoImplicit false

namespace Seeker.Prediction312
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
open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

open Seeker.Reuse116 (remaining)
open APFSib.OriginalResidual (residual one_residual_stays_one_after_any_further_word)


theorem putOne {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (k j : Fin 2) (ne : j ≠ k) :
    ∃ (u : Word Fr gTwo gTwo) (t : Room),
      paid C hr x (w.append u) t ∧ t.1 = s.1 ∧
      signAt t k = (false,false) ∧ signAt t j = signAt s j := by
  have all : ∀ v : Signs, v = (false,false) ∨ spin v = (false,false) ∨
      spin (spin v) = (false,false) ∨ spin (spin (spin v)) = (false,false) := by decide
  have q := turnPaid p k
  have r := turnPaid q k
  have a := signTurn s p.2.2.1.2.2 k
  have b := signTurn (after k s) q.2.2.1.2.2 k
  have c := signTurn (after k (after k s)) r.2.2.1.2.2 k
  rcases all (signAt s k) with h|h|h|h
  · exact ⟨Word.nil _,s,by rw [Word.append_nil]; exact p,rfl,h,rfl⟩
  · exact ⟨nativeWord k,_,q,rfl,a.trans h,signOther s k j ne⟩
  · refine ⟨(nativeWord k).append (nativeWord k),after k (after k s),?_,rfl,?_,?_⟩
    · rw [← Word.append_assoc]
      exact r
    · rw [b,a,h]
    · rw [signOther _ k j ne,signOther _ k j ne]
  · refine ⟨((nativeWord k).append (nativeWord k)).append (nativeWord k),
      after k (after k (after k s)),?_,rfl,?_,?_⟩
    · rw [← Word.append_assoc,← Word.append_assoc]
      exact turnPaid r k
    · rw [c,b,a,h]
    · rw [signOther _ k j ne,signOther _ k j ne,signOther _ k j ne]

theorem prepare {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) :
    ∃ (u : Word Fr gTwo gTwo) (t : Room), paid C hr x (w.append u) t ∧ t.1 = s.1 ∧
      signAt t 0 = (false,false) ∧ signAt t 1 = (false,false) := by
  obtain ⟨a,z,h,g,l,_⟩ := putOne p 0 1 (by decide)
  obtain ⟨b,t,f,k,r,m⟩ := putOne h 1 0 (by decide)
  rw [Word.append_assoc] at f
  exact ⟨a.append b,t,f,k.trans g,m.trans l,r⟩

end Seeker.Prediction312
