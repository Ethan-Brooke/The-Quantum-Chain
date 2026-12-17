/-
APF Foundation Ledger — private research, Seeker 227
name: APFSeeker_one_link_table_is_preserved_and_its_shared_local_quarter_turn_negates_the_diagonal_joint
title: Reading a single table on both ways preserves execution and doubles a local frame phase on the diagonal
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 562 target 1, Tube038 and the original sameWord.
statement: Reading a single table on both ways preserves execution and doubles a local frame phase on the diagonal. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheCommonTubeReturnFromBothProducts

set_option autoImplicit false

namespace Seeker.Return227

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start rawJoint target)
open APFOne.TicksBeforePair (site)
open APFOne.TurnWriter (writer writeServe)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Price086 (bill86)
open Seeker.Coupling (trial motion cutQ twiceQ)
open Seeker.Derivation (sameWord)
open Seeker.Tube038 (seat T)
open APFPaper6.TwoWaysGrid (JField zeroJ gainPair onlyAtJ tiedAt)
open APFPaper6.TwoWays (Joint2 singlet)
open APFSib.Links (tickFirstThrough tickSecondThrough)

theorem fixed {g h : Ctx} (w : Word Fr g h) {x : StQ g} {y : StQ h}
    (e : Executes stepQO w x y) : y.1.2 = x.1.2 := by
  induction w with
  | nil => cases e; rfl
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,v⟩ := e
    apply (ih v).trans
    cases f with
    | grid _ a => cases a <;> rfl
    | marks => rfl
    | knockBoth => rfl

theorem singleTable {g h : Ctx} (w : Word Fr g h) (x : St g) (L : LinksQ)
    (y : StQ h) (go : Executes stepQO w ((x.1,L,L),x.2) y) :
    y = (((forgetQ y).1,L,L),(forgetQ y).2) := by
  have a : y.1.2 = (L,L) := fixed w go
  exact Prod.ext (Prod.ext rfl a) rfl

theorem coupledFrame (C : NNReal) {g h : Ctx} (w : Word Fr g h) (x : St g) (y : StQ h)
    (L : LinksQ) (n : V3 → ZMod 4) (go : Executes stepQO w ((x.1,L,L),x.2) y) :
    let change := fun (c : Ctx) (z : StQ c) => gaugeQO false n (c := c) (gaugeQO true n (c := c) z)
    let s : StQ g := ((x.1,L,L),x.2)
    (change g s).1.2 = (turnLinksAll n L,turnLinksAll n L) ∧
    Executes stepQO w (change g s) (change h y) ∧
    (change h y).1.2 = (turnLinksAll n L,turnLinksAll n L) ∧
    (∀ v : WordFrom Fr g, InClassQO C g (change g s) v ↔ InClassQO C g s v) := by
  intro change s
  have a := (a_word_of_the_quarter_turn_one_world_runs_after_a_turn_exactly_as_it_ran
    true n w s (gaugeQO true n y)).2 ⟨y,rfl,go⟩
  have b := (a_word_of_the_quarter_turn_one_world_runs_after_a_turn_exactly_as_it_ran
    false n w (gaugeQO true n s) (change h y)).2 ⟨_,rfl,a⟩
  refine ⟨rfl,b,fixed w b,fun v => ?_⟩
  exact (what_can_follow_in_the_quarter_turn_one_world_is_unchanged_by_a_turn
    C false n g (gaugeQO true n s) v).trans
      (what_can_follow_in_the_quarter_turn_one_world_is_unchanged_by_a_turn C true n g s v)

theorem diagonal {g : Ctx} (x : StQ g) (n : V3 → ZMod 4) (p : V3) (e : n p = 1) :
    let j := x.1.1.2 p p
    (gaugeQO false n (gaugeQO true n x)).1.1.2 p p =
      CornerScalar.joint (-1,0) j := by
  intro j
  change APFSib.Links.turnSecondAtEach n (APFSib.Links.turnFirstAtEach n x.1.1.2) p p = _
  unfold APFSib.Links.turnSecondAtEach APFSib.Links.turnFirstAtEach
  rw [e]
  have one (v : Num4) : APFSib.Links.iPow 1 v = turnInPlace uTurn v := rfl
  simp only [one]
  simp [j,CornerScalar.joint,CornerScalar.num,TwoWays.cmul,TwoWaysGrid.swapJ,
    turnInPlace,uTurn,qmul]

end Seeker.Return227
