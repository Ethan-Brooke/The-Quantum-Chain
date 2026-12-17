/-
APF Foundation Ledger — private research, Seeker 239
name: APFSeeker_one_marks_wire_reproduces_both_knocks_and_keeps_exactly_the_same_records_in_every_context
title: The single wire reproduces the raw marks and the exact kept addresses in every billing context
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 191, 200 and 221, K4 row 2272, Seeker 238.
statement: The single wire reproduces the raw marks and the exact kept addresses in every billing context.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Definitions.Def_APFSeeker_TheSingleWireSubstituteAndTheFieldTurnOnRawRooms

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

open APFMark.KeptOfTwo
open APFMark.Wired (one_wire_after_another_is_a_wire each_knock_is_one_wire_of_the_context_of_two
  a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part
  a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part)

theorem bothRun (m : Memory) :
    runWire twoModulators.dims bothWire m = knockFirst (knockSecond m) := by
  rw [bothWire,one_wire_after_another_is_a_wire,
    (each_knock_is_one_wire_of_the_context_of_two m).2,
    (each_knock_is_one_wire_of_the_context_of_two _).1]

theorem firstSide (z : Memory) :
    sideAt twoModulators.dims twoModulators.content 0 (knockFirst (knockSecond z)) =
    sideAt twoModulators.dims twoModulators.content 0 (knockFirst z) := by
  rw [the_side_of_the_first_place_is_the_side_of_the_first_part,
    the_side_of_the_first_place_is_the_side_of_the_first_part,
    (a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part _).1,
    (a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part z).1,
    (a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part z).2]

theorem bothKeys (m : MCtx) :
    APFMark.Words.keptFrag m _ _ (.wire twoModulators bothWire) =
      APFMark.Words.keptFrag m _ _ (.wire twoModulators knockFirstWire) ∪
      APFMark.Words.keptFrag m _ _ (.wire twoModulators knockSecondWire) := by
  by_cases h : twoModulators = m
  · subst m
    rw [each_knock_keeps_exactly_its_own_places_record.1,
      each_knock_keeps_exactly_its_own_places_record.2]
    ext i
    rw [APFMark.Words.what_a_wire_keeps]
    have run : runWire twoModulators.dims bothWire =
        fun z => knockFirst (knockSecond z) := funext bothRun
    rw [run]
    let z : Memory := (fun _ => Form.blank,fun _ => Form.blank)
    fin_cases i
    · refine iff_of_true ⟨z,?_⟩ (by decide)
      exact (firstSide z).trans_ne from_nothing_each_knock_changes_its_own_places_side.1
    · refine iff_of_true ⟨z,?_⟩ (by decide)
      exact (the_first_knock_leaves_the_second_places_side (knockSecond z)).trans_ne
        from_nothing_each_knock_changes_its_own_places_side.2
  · simp [APFMark.Words.keptFrag,h]

theorem sameKeys (o : Ctx) {g h : Ctx} (f : Fr g h) :
    keptFrag o g h (plain f) = keptFrag o g h f := by
  cases f with
  | grid => rfl
  | marks => rfl
  | knockBoth a =>
    simp only [plain,silent,keptFrag,bothKeys]

theorem runsSame {g h : Ctx} (f : Fr g h) (x : St g) :
    runs (plain f) x ↔ runs f x := by
  cases f <;> exact Iff.rfl

theorem actSame {g h : Ctx} (f : Fr g h) (x : St g) :
    act f x = (rotate h)^[turns f] (act (plain f) x) := by
  cases f with
  | grid => rfl
  | marks => rfl
  | knockBoth a => exact Prod.ext rfl (bothRun x.2).symm

end Seeker.Raw239
