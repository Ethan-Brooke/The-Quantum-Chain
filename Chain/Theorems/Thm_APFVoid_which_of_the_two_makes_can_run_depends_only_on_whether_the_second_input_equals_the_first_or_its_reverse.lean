/-
name: APFVoid_which_of_the_two_makes_can_run_depends_only_on_whether_the_second_input_equals_the_first_or_its_reverse
title: Which of the two makes can run depends only on whether the second input equals the first or its reverse
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. For any complex entry, not nought, the matched make is open just when the second input is the first, or its reverse.
 2. With nought in both, neither is open.
note: A calibration of the comparer, on any book. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TwoInputsWithOneCommonHeadingAlikeOrReversed
import Theorems.Thm_APFVoid_two_native_crossings_and_a_bank_of_two_guarded_makes_record_whether_the_two_ports_agree_and_give_the_ports_back
import Definitions.Def_APFVoid_APortForkedByACrossingTheRegisterWhereTheTwoMeetAndTheTwoOfferedMakes

set_option autoImplicit false

namespace Astra.RelativePortLaw093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3

open PortComparer093 (split)

theorem channels (B : MarkWorld.Rc → Bool) (a c : ℤ) (like : Bool) :
    (split (source B a c like)).2 =
      if like then ⟨2*(a-c),2*(a+c),0,0⟩ else ⟨0,0,2*(a+c),2*(c-a)⟩ := by
  cases like <;> apply Num4.ext <;> simp [split,source,MarkWorld.act,MarkWorld.relay] <;> ring

theorem relative (B : MarkWorld.Rc → Bool) (a c : ℤ) (h : a≠0 ∨ c≠0) (like b : Bool) :
    MarkWorld.SideOpen b (split (source B a c like)).2 ↔ b=like := by
  rw [channels]
  cases like <;> cases b <;> simp [MarkWorld.SideOpen] <;> omega

theorem empty (B : MarkWorld.Rc → Bool) (like b : Bool) :
    ¬ MarkWorld.SideOpen b (split (source B 0 0 like)).2 := by
  rw [channels]; cases like <;> cases b <;> simp [MarkWorld.SideOpen]

end Astra.RelativePortLaw093
