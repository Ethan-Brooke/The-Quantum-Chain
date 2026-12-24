/-
name: APFVoid_A_change_of_words_and_its_undoing_that_do_not_see_where_a_word_is_cut_in_two_keep_the_number_of_visits_and_carry_one_visit_only_to_a_history_with_the_fourth_nought
title: A change of words and its undoing that do not see where a word is cut in two keep the number of visits, and carry one visit only to a history with the fourth nought
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 046, one encounter, a vacant visit and the empty history on 096 (Closet void/primitive-096), 23 December 2026, 17:59. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 empty, parts, lower, reference, repeated, primitive, criterion, oppositeWord.
note: P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AChangeThatDoesNotSeeWhereAWordIsCutAndAChangeThatUndoesAnother
import Theorems.Thm_APFVoid_With_a_decoder_for_each_later_question_that_does_not_see_how_the_total_was_made_up_the_one_visit_is_carried_to_a_history_exactly_when_the_fourth_nought_holds
import Definitions.Def_APFVoid_AChangeThatLeavesADecoderForEachLaterQuestionAndOneThatKeepsOneVisitApartFromNone

set_option autoImplicit false

noncomputable section

namespace Astra.Cut046

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open Line096 (Line Try Pass stop obs arm pair enabled permits)

open LineWire096 (tab finish)

open JointFlight096 (Slot)

open JointReading096 (grid)

open Written096 (markedHere)

open Selected096 (Cut)

open Complete096 (input)

open SameStop096 (Ends)

open Lone096 (Tap Tape cell done val)

open Lone096.Tap

open Balance046 (same exactSame together stretch value rev opposite)

open ReturnPass096 (blank)

open RoundVoid096 (reversals check)

open Isolated046 (supplies)

theorem empty {F G} (h : slide F) (u : undoes F G) : F []=[] := by
  have a := ((exactSame _ _).mp (u [])).1
  have b := ((exactSame _ _).mp (h (G []) (G []))).1
  rw [List.length_append,List.length_append] at b
  exact List.length_eq_zero_iff.mp (by simp only [List.length_nil] at a;omega)

theorem parts {F G} (h : slide F) (u : undoes F G) (p q : Tape) :
    (F (p++q)).length=(F p).length+(F q).length ∧
      val (F (p++q))=val (F p)+val (F q) := by
  have e := (exactSame _ _).mp (h p q)
  rw [empty h u,List.append_nil,List.length_append,together] at e
  exact ⟨e.1.symm,e.2.symm⟩

theorem lower {F G} (h : slide F) (k : slide G) (u : undoes F G) (v : undoes G F)
    (p : Tape) : p.length≤(F p).length := by
  induction p with
  | nil => simp
  | cons i p ih =>
    have a := ((exactSame _ _).mp (v [i])).1
    have b : (F [i]).length≠0 := by
      intro e
      rw [List.length_eq_zero_iff.mp e,empty k v] at a
      exact Nat.zero_ne_one a
    change p.length+1≤(F ([i]++p)).length
    rw [(parts h u [i] p).1]; omega

theorem reference {F G} (h : slide F) (k : slide G) (u : undoes F G) (v : undoes G F)
    (p : Tape) : (F p).length=p.length := by
  have a := lower k h v u (F p)
  rw [((exactSame _ _).mp (v p)).1] at a
  exact Nat.le_antisymm a (lower h k u v p)

theorem repeated {F G} (h : slide F) (u : undoes F G) (n : ℕ) :
    val (F (List.replicate n rest))=n*val (F [rest]) := by
  induction n with
  | zero => rw [List.replicate_zero,empty h u,Balance046.nilVal]; simp
  | succ n ih =>
    rw [List.replicate_succ]
    change val (F ([rest]++List.replicate n rest))=_
    rw [(parts h u _ _).2,ih,Nat.cast_succ,add_mul,one_mul,add_comm]

/-- There is no blank-fixing hypothesis here. Only the one supplied
    comparison is used to pin down what a vacancy does. -/
theorem primitive {F G} (h : slide F) (k : slide G) (u : undoes F G) (v : undoes G F)
    {t : Trace} (r : reversals t) (ne : 0<t.length) (s : supplies t F) :
    allOnce t ∧ val (F [up])=1 ∧ val (F [rest])=0 := by
  obtain ⟨n,len,aCount⟩ := (Rounds096.balanced 2 four.ge t).mp r
  have e := ((Isolated046.sameRoom _ _).mp s).2
  rw [aCount a,len,stretch,show List.replicate 1 up=[up] by rfl,
    (parts h u _ _).2,repeated h u] at e
  have x := Balance046.bound (F [up])
  have y := Balance046.bound (F [rest])
  rw [reference h k u v] at x y
  simp only [List.length_cons,List.length_nil] at x y
  have z : val (F [rest])=0 := by
    rcases (show val (F [rest])= -1 ∨ val (F [rest])=0 ∨ val (F [rest])=1 by omega) with j|j|j
    · rw [j,mul_neg_one] at e; omega
    · exact j
    · rw [j,mul_one] at e; omega
  rw [z,mul_zero] at e
  exact ⟨fun i => by rw [aCount i];omega,by omega,z⟩

theorem criterion {t : Trace} (r : reversals t) (ne : 0<t.length) :
    check t ↔ ∃ F G : Tape → Tape, slide F ∧ slide G ∧
      undoes F G ∧ undoes G F ∧ supplies t F := by
  constructor
  · intro ok
    have i : slide id := by
      intro p q
      simp only [id_eq,List.append_nil]
      exact (exactSame _ _).mpr ⟨rfl,rfl⟩
    have j : undoes id id := fun p => (exactSame p p).mpr ⟨rfl,rfl⟩
    exact ⟨id,id,i,i,j,j,(Isolated046.original r ne).mp ok⟩
  · rintro ⟨F,G,h,k,u,v,s⟩
    exact ((RoundVoid096.exactly t).mpr (primitive h k u v r ne s).1).2

theorem oppositeWord : slide rev ∧ undoes rev rev := by
  constructor
  · intro p q
    rw [rev,rev,rev,rev,List.map_nil,List.append_nil,List.map_append]
    exact (exactSame _ _).mpr ⟨rfl,rfl⟩
  · intro p
    rw [Balance046.reverseTwice]
    exact (exactSame _ _).mpr ⟨rfl,rfl⟩

end Astra.Cut046
