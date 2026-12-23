/-
name: APFVoid_one_common_word_that_runs_on_both_signs_leaves_equal_books_so_the_two_offered_words_are_needed_to_record_the_sign
title: One common word that runs on both signs leaves equal books, so the two offered words are needed to record the sign
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. The two complete words, offered to either field: only the field lets its own first make run.
 2. One word that runs on both, from equal books and memories, leaves them equal.
 3. A word that gives the home reference back does so too.
note: The inlet is mounted from outside: its spatial connections are assumed, and an old native word cannot supply them (FiveTrials093). A conditional apparatus, not a new input. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFVoid_a_native_word_that_gives_the_home_reference_back_has_made_no_grid_record_and_leaves_the_same_books_on_both_signs
import Theorems.Thm_APFVoid_native_words_alone_record_agreement_or_opposition_serve_and_answer_after_the_keeper_at_five_epsilon
import Definitions.Def_APFVoid_NativeWordsWithNoGridMakeAndTwoRoomsWithEqualBooksAndMemories
import Definitions.Def_APFVoid_TheTwoNativeWordsThatMarkASignServeAndReadItAgain

set_option autoImplicit false

namespace Astra.NativeRouting093

open APFPaper1.Continuation APFPaper6 APFOne

open Seeker.Dispatch (Room)

open Seeker.Contact (Memory)

open NativeKeeper093

open NativeReference093 (same)

open TicksBeforePair (site)

set_option cbv.warning false in
/-- At the second junction the same two packets again arrive on opposite headings.
    The two junctions have the same receiving clock, and neither carries the home reference. -/
theorem otherJunction :
    NativeFringe093.fifth (PortFlight093.packet false 4) site ⟨1,-4,0⟩ =
      (⟨0,4,0,0⟩,⟨4,0,0,0⟩) ∧
    NativeFringe093.fifth (PortFlight093.packet true 4) site ⟨1,-4,0⟩ =
      (⟨0,0,-4,0⟩,⟨0,0,0,4⟩) ∧
    NativeFringe093.fifth (Seeker.Coupling.source false) site ⟨1,-4,0⟩ = TwoWaysGrid.zeroJ := by
  decide_cbv

/-- Offer the same pair of complete native words to either field. Only the field can
    enable its own first making. Every subsequent operation, including the read, is fixed. -/
theorem bank (d arm : Bool) (m : Memory) (C : NNReal) (hr : Respects C) :
    KeptSign093.possible (offer arm arm) (root d m) ↔ d=arm := by
  constructor
  · rintro ⟨y,go⟩
    obtain ⟨_,h,_⟩ := (executes_append step _ _ _ _).mp go
    obtain ⟨_,p,_⟩ := (executes_append step _ _ _ _).mp h
    obtain ⟨cut,a,_⟩ := (executes_append step _ _ _ _).mp p
    exact (opens d arm m).mp ⟨cut,a⟩
  · rintro rfl; exact (wholeRun d d m C hr).mpr rfl

private theorem sameStep {g h : Ctx} (f : Fr g h) (x y : St g) (s : same x y) :
    same (act f x) (act f y) := by
  obtain ⟨book,mem⟩ := s
  cases f with
  | grid _ op =>
    cases op with
    | rd | rdPair | tick1 | tick2 => exact ⟨book,mem⟩
    | mk w p v =>
      refine ⟨?_,mem⟩
      simp only [act,TiedGrid.act,TiedGrid.made,book]
    | mkPair p v =>
      refine ⟨?_,mem⟩
      simp only [act,TiedGrid.act,TiedGrid.madePair,book]
  | marks _ op => exact ⟨book,congrArg (APFMark.Words.act op) mem⟩
  | knockBoth => exact ⟨book,congrArg (fun m => APFMark.Inside.knockFirst (APFMark.Inside.knockSecond m)) mem⟩

/-- Identical words on equal initial books and memories leave equal registers whenever both
    histories run. A field-dependent choice of successful native arm is essential for two books. -/
theorem oneWord {g h : Ctx} (w : Word Fr g h) (x y : St g) (s : same x y) :
    same (FieldContinuation.terminal w x) (FieldContinuation.terminal w y) := by
  induction w with
  | nil => exact s
  | cons f w ih => exact ih _ _ (sameStep f x y s)

theorem fixedHome (w : Seeker.Trial150.LocalWord) (m : Memory) (shadow : Room)
    (fix : (FieldContinuation.terminal w shadow).1.2 site site = FixedReference093.home) :
    (KeptSign093.possible w (root false m) ↔ KeptSign093.possible w (root true m)) ∧
    same (FieldContinuation.terminal w (root false m)) (FieldContinuation.terminal w (root true m)) ∧
    (FieldContinuation.terminal w (root false m)).1.1 = (fun _ => false) :=
  NativeReference093.noSignRecord w shadow _ _ fix ⟨rfl,rfl⟩

end Astra.NativeRouting093
