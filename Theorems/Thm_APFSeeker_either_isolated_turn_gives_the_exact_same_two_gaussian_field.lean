/-
APF Foundation Ledger — private research, Seeker 223
name: APFSeeker_either_isolated_turn_gives_the_exact_same_two_gaussian_field
title: Both isolated actions explain the identical full field and opposite factor scores
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, 146 registration, 222 sign test, TwoG and JointSheets.
statement: Both isolated actions explain the identical full field and opposite factor scores. The compensation is a chosen word.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoRegisteredHomesAndAChosenCompensatedTurn

set_option autoImplicit false

namespace Seeker.Homes223

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFMark.Inside (twoModulators sideAt)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (pairF JField)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (whereAt endpoint spent)
open Seeker.Knock132 (afterMem nativeWord after)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFSib.JointSheets

open Seeker.SourceJoin146 (composite start)
open Seeker.SourceMap146 (scaled extractLeft extractRight scale32)

theorem asPair (u v : Num4) :
    toJ (TwoWays.pairOf u v) = APFTwoG.TwoWays.pairOf (toN u) (toN v) := rfl

theorem balance (u v : Num4) :
    turnJ (TwoWays.pairOf u v) = TwoWays.pairOf (TwoWays.quarter u) v ∧
    turnJ (TwoWays.pairOf u v) = TwoWays.pairOf u (TwoWays.quarter v) := by
  constructor <;> apply Prod.ext <;> apply Num4.ext <;>
    simp [turnJ,turnInPlace,uTurn,qmul,TwoWays.pairOf,TwoWays.cmul,TwoWays.quarter] <;> ring

theorem factors (tag : Bool) (s : Room) (p : V3) :
    left (turned tag s) p = TwoWays.quarter (left s p) ∧
    right (turned tag s) p = TwoWays.quarter (right s p) := by
  constructor <;> apply Num4.ext <;>
    simp [left,right,scaled,scale32,extractLeft,extractRight,turned,turnField,
      turnJ,turnInPlace,uTurn,qmul,TwoWays.quarter]

theorem product (a tag : Bool) (s : Room)
    (hs : s.1.2 = composite (start true) (start false)) :
    (turned tag s).1.2 = composite (l a tag) (r a tag) := by
  change turnField s.1.2 = _
  rw [hs]
  funext p q
  change turnJ (TwoWays.pairOf (left (start true) p) (right (start false) q)) =
    TwoWays.pairOf (left (l a tag) p) (right (r a tag) q)
  cases a
  · change _ = TwoWays.pairOf _ (right (turned tag (start false)) q)
    rw [(factors tag _ q).2]
    exact (balance _ _).2
  · change _ = TwoWays.pairOf (left (turned tag (start true)) p) _
    rw [(factors tag _ p).1]
    exact (balance _ _).1

theorem onTwoG (a tag : Bool) (s : Room)
    (hs : s.1.2 = composite (start true) (start false)) (p q : V3) :
    toJ ((turned tag s).1.2 p q) =
      APFTwoG.TwoWays.pairOf (toN (left (l a tag) p)) (toN (right (r a tag) q)) := by
  rw [product a tag s hs]
  exact asPair _ _

theorem calibrationAtHomes :
    left (start true) site = ⟨32,0,0,0⟩ ∧ right (start false) remote = ⟨1,0,0,0⟩ := by
  obtain ⟨hl,hr,_⟩ := Binding146.directions Seeker.Pair083.named83
  change (start true).1.2 = _ at hl
  change (start false).1.2 = _ at hr
  rw [left,right,hl,hr,SourceMap146.left,SourceMap146.right]
  simp [scaled,SourceCut146.point,SourceCut146.up,scale32]

theorem exactScore (a tag : Bool) : reading a tag = if a then 32 else -32 := by
  obtain ⟨hl,hr⟩ := calibrationAtHomes
  cases a
  · unfold reading
    change scoreJM (pairM (heading (toN (left (start true) site)))
      (heading (toN (right (turned tag (start false)) remote)))) _ = -32
    rw [(factors tag _ _).2,hl,hr]
    decide
  · unfold reading
    change scoreJM (pairM (heading (toN (left (turned tag (start true)) site)))
      (heading (toN (right (start false) remote)))) _ = 32
    rw [(factors tag _ _).1,hl,hr]
    decide

end Seeker.Homes223
