/-
APF Foundation Ledger — private research, Seeker 226
name: APFSeeker_no_other_fragment_moves_an_entry_out_of_its_first_way_parity
title: Marks, projections and second-way motion preserve the support condition throughout a typed history
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, Sib 559, TrialField140, Trial142, Seeker 225.
statement: Marks, projections and second-way motion preserve the support condition throughout a typed history. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_first_clock_restricts_all_first_way_support_to_one_parity

set_option autoImplicit false

namespace Seeker.Link226

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open APFOne.TubeForm (tubeFormLinks)
open APFSib.Undoing (nudgedTube)
open Seeker.TrialField140 (liftRoom setFirst)
open Seeker.Trial142 (served reached context flight)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (keys)
open Seeker.Price086 (bill86)
open APFPaper6.TwoWaysGrid (JField zeroJ)

open APFPaper6.TwoWaysGrid (madeF madePairF onlyAtJ)
open APFSib.Links

theorem keepMade {i : Fin 3} {F : JField} (h : supported i F) (a : Bool) (p : V3) (b : Bool) :
    supported i (madeF a p b F) := by
  intro x y hx
  cases a
  · change (if y = p then TwoWays.gainSecond b (F x p) else zeroJ) = zeroJ
    rw [h x p hx]
    split <;> cases b <;> rfl
  · change (if x = p then TwoWays.gainFirst b (F p y) else zeroJ) = zeroJ
    split
    · subst x
      rw [h p y hx]
      cases b <;> rfl
    · rfl

theorem keepPair {i : Fin 3} {F : JField} (h : supported i F) (p : V3) (b : Bool) :
    supported i (madePairF p b F) := by
  intro x y hx
  unfold madePairF onlyAtJ
  split
  · next e =>
      rw [h p p (e.1 ▸ hx)]
      cases b <;> rfl
  · rfl

theorem keepSecond {i : Fin 3} {F : JField} (h : supported i F)
    (k : Fin 3) (L : V3 → ZMod 4) : supported i (tickSecondThrough k L F) := by
  intro p q hp
  have row : ∀ q, F p q = zeroJ := fun q => h p q hp
  simp [tickSecondThrough,tickThrough,row,zeroJ,APFPaper6.MarkWorld.relay,iPow_zero_num,trueFrom]

theorem keepStep {g j : Ctx} (f : Fr g j) (x : StQ g) (h : safe x) : safe (actQO f x) := by
  cases f with
  | @grid c _ _ z =>
    cases z with
    | rd | rdPair => exact h
    | mk a p d => exact keepMade h a p d
    | mkPair p d => exact keepPair h p d
    | tick1 => exact advance c.1 _ x.1.2.1 h
    | tick2 => exact keepSecond h (c.2+1) (x.1.2.2 (c.2+1))
  | marks => exact h
  | knockBoth =>
    intro p q hp
    change APFOne.turnJ (x.1.1.2 p q) = _
    rw [h p q hp]
    rfl

theorem sameStep {g j : Ctx} (f : Fr g j) (x : StQ g) (R : LinksQ) (h : safe x)
    (e : agrees x.1.2.1 R) : actQO f (setFirst R x) = setFirst R (actQO f x) := by
  cases f with
  | @grid c _ _ z =>
    cases z with
    | tick1 =>
      have m := linkStep e c.1 _ h
      exact congrArg (fun F => (((x.1.1.1,F),(R,x.1.2.2)),x.2)) m.symm
    | _ => rfl
  | _ => rfl

end Seeker.Link226
