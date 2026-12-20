/-
APF Foundation Ledger — private research, Seeker 239
name: APFSeeker_every_word_has_a_step_for_step_marks_alternative_with_the_same_book_and_raw_marks
title: The substitute has no joint knocks and reaches the same raw data up to a counted field turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 191, 200 and 221, K4 row 2272, Seeker 238.
statement: The substitute has no joint knocks and reaches the same raw data up to a counted field turn.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_one_marks_wire_reproduces_both_knocks_and_keeps_exactly_the_same_records_in_every_context
import Theorems.Thm_APFSeeker_a_common_turn_passes_through_every_typed_word_on_the_original_rooms

set_option autoImplicit false

namespace Seeker.Raw239

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf thenWire)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Domain089 (context89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Knock132 Seeker.Self232 Seeker.Keep233
open Seeker.Hand234
open Seeker.Join235
open Seeker.Factor236 APFOccupant.AnyRings
open APFMark.Inside (signZ)
open Seeker.Link237
open APFPaper6.TwoWaysGrid (JField tickSecond)
open Seeker.Dual238
open APFMark.Inside (knockFirstWire knockSecondWire knockFirst knockSecond)

theorem noJoint {g h : Ctx} (u : Word Fr g h) : countTurns (substitute u) = 0 := by
  induction u with
  | nil => rfl
  | cons f u ih => cases f <;> simp only [substitute,countTurns,plain,silent,turns,ih,Nat.zero_add]

theorem sameLength {g h : Ctx} (u : Word Fr g h) :
    stepsIn (substitute u) = stepsIn u := by
  induction u with
  | nil => rfl
  | cons f u ih => rw [substitute,stepsIn,stepsIn,ih]

theorem sameUnion (o : Ctx) {g h : Ctx} (u : Word Fr g h) :
    keptByFragments keptFrag o (substitute u) = keptByFragments keptFrag o u := by
  induction u with
  | nil => rfl
  | cons f u ih => rw [substitute,keptByFragments,keptByFragments,sameKeys,ih]

theorem everyCut {g h d : Ctx} (u : Word Fr g h) (v : Word Fr h d) :
    substitute (u.append v) = (substitute u).append (substitute v) := by
  induction u with
  | nil => rfl
  | cons f u ih => simp only [Word.append,substitute,ih]

theorem exactRun {g h : Ctx} (u : Word Fr g h) (x : St g) (z : St h) :
    Executes step u x z ↔ ∃ y, Executes step (substitute u) x y ∧
      z = (rotate h)^[countTurns u] y := by
  induction u with
  | nil =>
    constructor
    · intro e
      exact ⟨x,rfl,Eq.symm e⟩
    · rintro ⟨y,e,rfl⟩
      exact e
  | cons f u ih =>
    constructor
    · rintro ⟨m,⟨ok,rfl⟩,e⟩
      rw [actSame] at e
      obtain ⟨t,rest,rfl⟩ := (follow u _ _ (turns f)).mp e
      obtain ⟨y,run,rfl⟩ := (ih _ _).mp rest
      refine ⟨y,⟨_,⟨(runsSame f x).mpr ok,rfl⟩,run⟩,?_⟩
      rw [countTurns,Function.iterate_add_apply]
    · rintro ⟨y,⟨m,⟨ok,rfl⟩,run⟩,rfl⟩
      refine ⟨_,⟨(runsSame f x).mp ok,rfl⟩,?_⟩
      rw [actSame,countTurns,Function.iterate_add_apply]
      exact (follow u _ _ (turns f)).mpr ⟨_,(ih _ _).mpr ⟨y,run,rfl⟩,rfl⟩

theorem literal {h : Ctx} (y : St h) (n : ℕ) :
    ((rotate h)^[n] y).1.1 = y.1.1 ∧ ((rotate h)^[n] y).2 = y.2 ∧
    ((rotate h)^[n] y).1.2 = APFOne.turnField^[n] y.1.2 := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' APFOne.turnField]
    exact ⟨ih.1,ih.2.1,congrArg APFOne.turnField ih.2.2⟩

end Seeker.Raw239
