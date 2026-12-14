/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_the_split_keys_statements_for_registered_local_actions
title: Split keys in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, SplitKeys146.lean and its original source and build records.
statement: Establishes split keys results for registered local actions, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_split_field_statements_for_registered_local_actions

set_option autoImplicit false

open APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open Seeker.TwoHomes145 (remote)

namespace Seeker.Split146

theorem blankAt (m : Seeker.Contact.Memory) (axis turn : Bool) (p : V3) :
    (pre m).1.1 (TiedGrid.wayRec axis (0,0) p turn) = false := by
  let k := TiedGrid.wayRec axis (0,0) p turn
  change Function.update (TwoHomes145.arrived (Derivation.flatFinish m)).1.1 (pairKey remote) true k = false
  rw [Function.update_of_ne (by simp [k,TiedGrid.wayRec,pairKey,TiedGrid.pairRec])]
  rfl

theorem wayEntry (m : Seeker.Contact.Memory) (axis turn : Bool) (p : V3) :
    (endpoint m).1.1 (TiedGrid.wayRec axis (0,0) p turn) = true ↔
      p = whereAt axis ∧ turn = true := by
  let k := TiedGrid.wayRec axis (0,0) p turn
  change Function.update (Function.update (pre m).1.1 (key true) true) (key false) true k = true ↔ _
  have e (a : Bool) : k = key a ↔ axis = a ∧ p = whereAt a ∧ turn = true := by
    cases axis <;> cases a <;> simp [k,key,TiedGrid.wayRec,TwoWaysGrid.recAt]
  by_cases a : k = key true
  · obtain ⟨rfl,h,u⟩ := (e true).mp a
    rw [a,Function.update_of_ne (by decide : key true ≠ key false),Function.update_self]
    simp [h,u]
  · by_cases b : k = key false
    · obtain ⟨rfl,h,u⟩ := (e false).mp b
      rw [b,Function.update_self]
      simp [h,u]
    · rw [Function.update_of_ne b,Function.update_of_ne a,blankAt]
      apply iff_of_false (by decide)
      rintro ⟨p0,u0⟩
      cases axis
      · exact b ((e false).mpr ⟨rfl,p0,u0⟩)
      · exact a ((e true).mpr ⟨rfl,p0,u0⟩)

end Seeker.Split146
