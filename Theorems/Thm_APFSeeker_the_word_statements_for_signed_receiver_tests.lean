/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_the_word_statements_for_signed_receiver_tests
title: Word in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Word161.lean and its original source and build records.
statement: Establishes word results for signed receiver tests, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheWordForSignedReceiverTests

set_option autoImplicit false

namespace Seeker.Word161

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge charge_append)

open Trial142 (clock context flight reached)

theorem aligns (i : Fin 3) (s : StQ (phase i)) : Executes stepQO (align i) s (aligned i s) := by
  fin_cases i
  · rfl
  · exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  · exact ⟨_,⟨trivial,rfl⟩,rfl⟩

theorem alignCost (i : Fin 3) : charge (align i) = ∅ := by
  fin_cases i <;> simp [align,next,charge,Word.single,keptByFragments,keptFrag,TiedGrid.kf]

theorem alignKeeps (i : Fin 3) (s : StQ (phase i)) :
    (aligned i s).1.1.1 = s.1.1.1 ∧ (aligned i s).2 = s.2 := by
  fin_cases i <;> exact ⟨rfl,rfl⟩

theorem run (n : Nat) (p : V3) (side : Bool) (x y : StQ gTwo) :
    Executes stepQO (response n p side) x y ↔ active n p side x ∧ y = terminal n p side x := by
  rw [response,executes_append]
  have mid := Trial142.flightRun n x
  have lit : runsQO (read n p side) (actQO (make n p side) (reached n x)) := Function.update_self ..
  constructor
  · rintro ⟨m,hm,z,⟨h,rfl⟩,w,⟨_,rfl⟩,tail⟩
    have eq := Trial142.uniqueEnd _ hm mid
    subst m
    exact ⟨h,Trial142.uniqueEnd _ tail (aligns _ _)⟩
  · rintro ⟨h,rfl⟩
    exact ⟨_,mid,_,⟨h,rfl⟩,_,⟨lit,rfl⟩,aligns _ _⟩

theorem cost (n : Nat) (p : V3) (side : Bool) :
    charge (response n p side) = {addr n p side} := by
  rw [response,charge_append,Trial142.flightCharge,Finset.empty_union]
  change keptFrag _ _ _ (make n p side) ∪ (keptFrag _ _ _ (read n p side) ∪ charge (align (clock n))) = _
  rw [alignCost]
  simp [make,read,addr,key,keptFrag,TiedGrid.kf,inlE,context]

theorem data (n : Nat) (p : V3) (side : Bool) (x : StQ gTwo) :
    (terminal n p side x).1.1.1 = Function.update x.1.1.1 (key n p side) true ∧
    (terminal n p side x).2 = x.2 := by
  obtain ⟨bk,mk⟩ := alignKeeps (clock n) (actQO (make n p side) (reached n x))
  obtain ⟨old,marks,_⟩ := Trial142.carried n x
  constructor
  · rw [show (terminal n p side x).1.1.1 = (actQO (make n p side) (reached n x)).1.1.1 from bk]
    change Function.update (reached n x).1.1.1 (key n p side) true = _
    rw [old]
  · exact mk.trans marks

end Seeker.Word161
