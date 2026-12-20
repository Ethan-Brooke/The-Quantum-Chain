/-
APF Foundation Ledger — private research, Seeker 296
name: APFSeeker_agreement_of_two_raw_expressions_propagates_cell_by_cell_along_every_wire
title: Agreement of two raw expressions propagates cell by cell along every wire
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 278, 291, 294, 295 and master c9a3405e.
statement: Agreement of two raw expressions propagates cell by cell along every wire. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_OneSwitchForChoosingBetweenOppositePairsOnTheServedSector

set_option autoImplicit false

namespace Seeker.Fold296

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (readCell)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Domain089 (context89)
open APFMark.Inside (twoModulators Wire runWire)
open Seeker.Destination291
open APFTwoG (NumG)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open Seeker.Orbit101 (laps101 room101)
open Seeker.Reference292
open APFPaper6.TurnRule3 (V3)
open Seeker.Home293 (fits)
open APFTwoG.TwoWays (jquarter)
open Seeker.Track294 (view turn checked)
open APFSib.Predictor (run SameFuture)
open Seeker.Contact (Memory)
open APFMark.Inside (drawCell sideAt)
open Seeker.Track294 (afterTwo twiceRoom twiceWord)

theorem inheritExpr {d : ℕ × ℕ} {x y z : APFMark.Listed.St d}
    (h : inheritsCell x y z) (a : Expr) :
    drawCell d x a = drawCell d y a → drawCell d x a = drawCell d z a := by
  induction a with
  | blank => exact fun _ => rfl
  | var n =>
    simp only [drawCell]
    split
    · exact h.1 _
    · split
      · exact h.2 _
      · exact fun _ => rfl
  | cross a ih =>
    simp only [drawCell,Form.cross.injEq]
    exact ih
  | beside a b ih ij =>
    simp only [drawCell,Form.beside.injEq]
    exact fun e => ⟨ih e.1,ij e.2⟩

theorem inheritWire {d : ℕ × ℕ} {x y z : APFMark.Listed.St d}
    (h : inheritsCell x y z) (v : Wire d) :
    inheritsCell (runWire d v x) (runWire d v y) (runWire d v z) :=
  ⟨fun i => inheritExpr h (v.1 i), fun i => inheritExpr h (v.2 i)⟩

theorem inheritRepeat {d : ℕ × ℕ} {x y z : APFMark.Listed.St d}
    (h : inheritsCell x y z) (v : Wire d) (n : ℕ) :
    inheritsCell ((runWire d v)^[n] x) ((runWire d v)^[n] y) ((runWire d v)^[n] z) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact inheritWire ih v

theorem inheritEq {g : Ctx} {x y z : St g} (h : inherits x y z) (e : x = y) : x = z := by
  subst y
  exact Prod.ext h.2.1 (Prod.ext (funext fun i => h.2.2.1 i rfl)
    (funext fun i => h.2.2.2 i rfl))

end Seeker.Fold296
