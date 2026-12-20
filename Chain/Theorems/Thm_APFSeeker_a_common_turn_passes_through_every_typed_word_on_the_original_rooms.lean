/-
APF Foundation Ledger — private research, Seeker 239
name: APFSeeker_a_common_turn_passes_through_every_typed_word_on_the_original_rooms
title: Exact endpoint transport under any number of common field turns through any original typed word
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 191, 200 and 221, K4 row 2272, Seeker 238.
statement: Exact endpoint transport under any number of common field turns through any original typed word.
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

open APFOne.Quarter

theorem constantFrame {g : Ctx} (x : St g) :
    gaugeQO false (fun _ => 1) (evenQO x) = evenQO (rotate g x) := by
  refine Prod.ext (Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)) rfl
  · funext p q
    rfl
  · funext k p
    change (0 : ZMod 4) + 1 - 1 = 0
    simp

theorem embedRun {g h : Ctx} (u : Word Fr g h) (x : St g) (z : St h) :
    Executes stepQO u (evenQO x) (evenQO z) ↔ Executes step u x z := by
  rw [at_even_links_a_word_of_the_quarter_turn_one_world_runs_as_in_the_one_world]
  constructor
  · rintro ⟨y,e,a⟩
    have same : z = y := congrArg (fun v : StQ h => (v.1.1,v.2)) e
    exact same.symm ▸ a
  · exact fun a => ⟨z,rfl,a⟩

theorem oneTurn {g h : Ctx} (u : Word Fr g h) (x : St g) (z : St h) :
    Executes step u (rotate g x) z ↔ ∃ y, Executes step u x y ∧ z = rotate h y := by
  rw [← embedRun,← constantFrame,
    a_word_of_the_quarter_turn_one_world_runs_after_a_turn_exactly_as_it_ran]
  constructor
  · rintro ⟨v,t,a⟩
    obtain ⟨y,rfl,b⟩ :=
      (at_even_links_a_word_of_the_quarter_turn_one_world_runs_as_in_the_one_world u x v).mp a
    rw [constantFrame] at t
    exact ⟨y,b,congrArg (fun w : StQ h => (w.1.1,w.2)) t⟩
  · rintro ⟨y,b,rfl⟩
    exact ⟨evenQO y,(constantFrame y).symm,(embedRun u x y).mpr b⟩

theorem follow {g h : Ctx} (u : Word Fr g h) (x : St g) (z : St h) (n : ℕ) :
    Executes step u ((rotate g)^[n] x) z ↔
      ∃ y, Executes step u x y ∧ z = (rotate h)^[n] y := by
  induction n generalizing z with
  | zero =>
    constructor
    · exact fun e => ⟨z,e,rfl⟩
    · rintro ⟨y,b,rfl⟩
      exact b
  | succ n ih =>
    rw [Function.iterate_succ_apply',oneTurn]
    constructor
    · rintro ⟨v,e,rfl⟩
      obtain ⟨y,b,rfl⟩ := (ih v).mp e
      exact ⟨y,b,(Function.iterate_succ_apply' _ _ _).symm⟩
    · rintro ⟨y,b,rfl⟩
      exact ⟨_,(ih _).mpr ⟨y,b,rfl⟩,Function.iterate_succ_apply' _ _ _⟩

theorem classSame (C : NNReal) (g : Ctx) (x : St g) (n : ℕ) :
    InClass C g ((rotate g)^[n] x) = InClass C g x := by
  funext u
  apply propext
  refine and_congr_left fun _ => ?_
  constructor
  · rintro ⟨z,e⟩
    obtain ⟨y,b,_⟩ := (follow u.2 x z n).mp e
    exact ⟨y,b⟩
  · rintro ⟨z,e⟩
    exact ⟨_,(follow u.2 x _ n).mpr ⟨z,e,rfl⟩⟩

end Seeker.Raw239
