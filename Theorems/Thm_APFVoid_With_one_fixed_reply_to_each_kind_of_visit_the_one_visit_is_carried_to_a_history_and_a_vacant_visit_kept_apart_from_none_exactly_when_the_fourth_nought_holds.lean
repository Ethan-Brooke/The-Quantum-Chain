/-
name: APFVoid_With_one_fixed_reply_to_each_kind_of_visit_the_one_visit_is_carried_to_a_history_and_a_vacant_visit_kept_apart_from_none_exactly_when_the_fourth_nought_holds
title: With one fixed reply to each kind of visit, the one visit is carried to a history and a vacant visit kept apart from none exactly when the fourth nought holds
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 046, one encounter, a vacant visit and the empty history on 096 (Closet void/primitive-096), 23 December 2026, 17:59. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 split, slide, fixed, emptyTest, neutral, primitive, undoEnough, criterion.
note: That the same reply is given each time at the matched length is a premise. P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_OneFixedReplyForEachKindOfVisitAndTheWordItMakes
import Theorems.Thm_APFVoid_A_change_of_words_and_its_undoing_that_do_not_see_where_a_word_is_cut_in_two_keep_the_number_of_visits_and_carry_one_visit_only_to_a_history_with_the_fourth_nought
import Definitions.Def_APFVoid_AChangeThatDoesNotSeeWhereAWordIsCutAndAChangeThatUndoesAnother

set_option autoImplicit false

noncomputable section

namespace Astra.Local046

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

open Lone096 (play add)

theorem split (f : Rule) (p q : Tape) : act f (p++q) = act f p ++ act f q := by
  simp [act]

theorem slide (f : Rule) : Cut046.slide (act f) := by
  intro p q
  rw [split,show act f []=[] by rfl,List.append_nil]
  exact (exactSame _ _).mpr ⟨rfl,rfl⟩

theorem fixed (f : Rule) (p q : Tape) :
    play (act f (p++q))=(play (act f q)).append (suffix (act f p)) := by
  rw [split]
  generalize act f p=t
  induction t with
  | nil => simp [suffix,Word.append_nil]
  | cons i t ih =>
    rw [List.cons_append,play,suffix,ih]
    cases i <;> simp only [add,Word.append_assoc]

theorem emptyTest (p : Tape) : same p [] ↔ p=[] := by
  rw [exactSame]; simp only [List.length_nil,List.length_eq_zero_iff]
  exact ⟨And.left,fun e => ⟨e,by rw [e]⟩⟩

theorem neutral (f : Rule) (n : ℕ) :
    (act f (List.replicate n rest)).length=n*(f rest).length ∧
    val (act f (List.replicate n rest))=n*val (f rest) := by
  induction n with
  | zero => simp [act,Balance046.nilVal]
  | succ n ih =>
    rw [List.replicate_succ]
    change (f rest ++ act f (List.replicate n rest)).length=_ ∧
      val (f rest ++ act f (List.replicate n rest))=_
    rw [List.length_append,together,ih.1,ih.2,Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    constructor <;> apply add_comm

/-- A neutral flight is distinguished from no flight by the paid
    reference. Nothing is assumed about the signs or lengths of replies. -/
theorem primitive {f : Rule} {t : Trace} (r : reversals t) (ne : 0<t.length)
    (s : supplies t (act f)) (v : ¬ same (f rest) []) :
    allOnce t ∧ same (f up) [up] ∧ same (f rest) [rest] := by
  obtain ⟨n,len,counts⟩ := (Rounds096.balanced 2 four.ge t).mp r
  have h := (Isolated046.sameRoom _ _).mp s
  rw [counts a,len,stretch,show List.replicate 1 up=[up] by rfl,split,
    show act f [up]=f up by simp [act],List.length_append,together,
    (neutral _ _).1,(neutral _ _).2] at h
  have lo : 1≤(f rest).length := List.length_pos_iff.mpr (mt (emptyTest _).mpr v)
  have le : (f rest).length=1 := by
    by_contra e
    have b := Nat.mul_le_mul_left (4*n-1) (show 2≤(f rest).length by omega)
    omega
  rw [le,Nat.mul_one] at h
  have k : (f up).length=1 := by omega
  have x := Balance046.bound (f up)
  have y := Balance046.bound (f rest)
  rw [le] at y
  rw [k] at x
  have j := h.2
  have z : val (f rest)=0 := by
    rcases (show val (f rest)= -1 ∨ val (f rest)=0 ∨ val (f rest)=1 by omega) with l|l|l
    · rw [l,mul_neg_one] at j;omega
    · exact l
    · rw [l,mul_one] at j;omega
  rw [z,mul_zero] at j
  have vu : val [up]=1 := by rw [Balance046.head,Balance046.nilVal];rfl
  have vr : val [rest]=0 := by rw [Balance046.head,Balance046.nilVal];rfl
  refine ⟨fun i => ?_,(exactSame _ _).mpr ⟨k,?_⟩,(exactSame _ _).mpr ⟨le,z.trans vr.symm⟩⟩
  · rw [counts i];omega
  · rw [vu];omega

theorem undoEnough (f : Rule) {G : Tape → Tape}
    (u : Cut046.undoes G (act f)) : ¬same (f rest) [] := by
  intro h
  have e := (emptyTest _).mp h
  have x := ((exactSame _ _).mp (u [rest])).1
  have y := ((exactSame _ _).mp (u [])).1
  rw [show act f [rest]=[] by simp [act,e]] at x
  change (G []).length=0 at y
  rw [y] at x
  exact Nat.zero_ne_one x

theorem criterion {t : Trace} (r : reversals t) (ne : 0<t.length) :
    check t ↔ ∃ f : Rule, supplies t (act f) ∧ ¬ same (f rest) [] := by
  constructor
  · intro c
    let f : Rule := fun i => [i]
    have a : act f=id := by
      funext p; induction p with
      | nil => rfl
      | cons i p ih =>
        change i::act f p=i::p
        rw [ih];rfl
    refine ⟨f,?_,?_⟩
    · rw [a];exact (Isolated046.original r ne).mp c
    · rw [emptyTest];simp [f]
  · rintro ⟨f,s,v⟩
    exact ((RoundVoid096.exactly t).mpr (primitive r ne s v).1).2

end Astra.Local046
