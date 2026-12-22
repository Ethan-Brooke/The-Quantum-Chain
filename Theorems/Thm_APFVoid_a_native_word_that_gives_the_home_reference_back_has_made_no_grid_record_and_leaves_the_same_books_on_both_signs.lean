/-
name: APFVoid_a_native_word_that_gives_the_home_reference_back_has_made_no_grid_record_and_leaves_the_same_books_on_both_signs
title: A native word that gives the home reference back has made no grid record, and leaves the same books on both signs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. On any supplied field: a word after which the home joint is the original has no grid make in it.
 2. Such a word runs on both signs or on neither, from equal books and memories, and leaves them equal.
note: Even with both signed ports supplied. The inlet is mounted from outside: its spatial connections are assumed, and an old native word cannot supply them (FiveTrials093). A conditional apparatus, not a new input. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_NativeWordsWithNoGridMakeAndTwoRoomsWithEqualBooksAndMemories
import Theorems.Thm_APFVoid_after_the_keeper_the_two_signed_fields_are_each_others_reverse_and_no_native_word_that_reads_no_mark_tells_them_apart
import Definitions.Def_APFVoid_TheRoomsBeforeAndAfterTheWriterAMemoryReplacedAndWordsThatReadNoMark

set_option autoImplicit false

namespace Astra.NativeReference093

open APFPaper1.Continuation APFPaper6 APFOne

open TicksBeforePair (site)

open FiveMasks093 (masked)

open FixedReference093 (home)

open FieldContinuation (terminal)

private theorem next {g h : Ctx} (f : Fr g h) (x : St g) :
    (masked x.1.2 → masked (act f x).1.2) ∧ (¬clearFrag f → masked (act f x).1.2) := by
  cases f with
  | marks => exact ⟨id,fun n => (n trivial).elim⟩
  | knockBoth => exact ⟨FiveMasks093.turn,fun n => (n trivial).elim⟩
  | grid _ op =>
    cases op with
    | rd | rdPair => exact ⟨id,fun n => (n trivial).elim⟩
    | tick1 => exact ⟨FiveMasks093.first _,fun n => (n trivial).elim⟩
    | tick2 => exact ⟨FiveMasks093.second _,fun n => (n trivial).elim⟩
    | mk w p s => exact ⟨fun _ => FiveMasks093.way w p s _,fun _ => FiveMasks093.way w p s _⟩
    | mkPair p s => exact ⟨fun _ => FiveMasks093.pair p s _,fun _ => FiveMasks093.pair p s _⟩

private theorem propagate {g h : Ctx} (w : Word Fr g h) (x : St g) :
    (masked x.1.2 ∨ ¬clear w) → masked (terminal w x).1.2 := by
  induction w with
  | nil => exact fun a => a.elim id (fun n => (n trivial).elim)
  | cons f w ih =>
    intro a
    apply ih
    rcases a with m | n
    · exact Or.inl ((next f x).1 m)
    · by_cases c : clearFrag f
      · exact Or.inr (fun cw => n ⟨c,cw⟩)
      · exact Or.inl ((next f x).2 c)

/-- Holding or recovering the raw home at the prewriter cut excludes every earlier grid making,
    even on an arbitrary supplied field or a reference propagated through the same word. -/
theorem reference {g h : Ctx} (w : Word Fr g h) (x : St g)
    (fixed : (terminal w x).1.2 site site = home) : clear w := by
  by_contra n
  exact FiveHome093.excludes (propagate w x (Or.inr n)) fixed

private theorem fragment {g h : Ctx} (f : Fr g h) (x y : St g) (c : clearFrag f) (e : same x y) :
    (runs f x ↔ runs f y) ∧ same (act f x) (act f y) ∧ (act f x).1.1 = x.1.1 := by
  obtain ⟨eb,em⟩ := e
  cases f with
  | marks _ op =>
    exact ⟨by change APFMark.Words.runs op x.2 ↔ APFMark.Words.runs op y.2; rw [em],
      ⟨eb,congrArg (APFMark.Words.act op) em⟩,rfl⟩
  | knockBoth => exact ⟨Iff.rfl,⟨eb,congrArg (fun m => APFMark.Inside.knockFirst (APFMark.Inside.knockSecond m)) em⟩,rfl⟩
  | grid _ op =>
    cases op with
    | rd _ p s | rdPair p s => exact ⟨by change x.1.1 _ = true ↔ y.1.1 _ = true; rw [eb],⟨eb,em⟩,rfl⟩
    | tick1 | tick2 => exact ⟨Iff.rfl,⟨eb,em⟩,rfl⟩
    | mk | mkPair => exact False.elim c

theorem replay {g h : Ctx} (w : Word Fr g h) (x y : St g) (c : clear w) (e : same x y) :
    (KeptSign093.possible w x ↔ KeptSign093.possible w y) ∧
    same (terminal w x) (terminal w y) ∧ (terminal w x).1.1 = x.1.1 := by
  induction w with
  | nil => exact ⟨⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩⟩,e,rfl⟩
  | cons f w ih =>
    obtain ⟨guard,agree,book⟩ := fragment f x y c.1 e
    obtain ⟨tail,eq,old⟩ := ih _ _ c.2 agree
    have pre (s : St _) : KeptSign093.possible (.cons f w) s ↔
        runs f s ∧ KeptSign093.possible w (act f s) := by
      constructor
      · rintro ⟨z,t,⟨a,rfl⟩,b⟩; exact ⟨a,z,b⟩
      · rintro ⟨a,z,b⟩; exact ⟨z,_,⟨a,rfl⟩,b⟩
    exact ⟨(pre x).trans ((and_congr guard tail).trans (pre y).symm),eq,old.trans book⟩

/-- The object on which the home reference is recovered may be the actual field or a shadow.
    Every tested arm then has the same guard outcome and records on both prepared signs. -/
theorem noSignRecord {g h : Ctx} (w : Word Fr g h) (shadow x y : St g)
    (fixed : (terminal w shadow).1.2 site site = home) (registers : same x y) :
    (KeptSign093.possible w x ↔ KeptSign093.possible w y) ∧
    same (terminal w x) (terminal w y) ∧ (terminal w x).1.1 = x.1.1 :=
  replay w x y (reference w shadow fixed) registers

end Astra.NativeReference093
