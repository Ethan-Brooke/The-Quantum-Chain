/-
APF Foundation Ledger — private research, Seeker 296
name: APFSeeker_OneSwitchForChoosingBetweenOppositePairsOnTheServedSector
title: A common half turn chosen on the two held rings by one existing sign
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 278, 291, 294, 295 and master c9a3405e.
statement: A common half turn chosen on the two held rings by one existing sign. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_bit_completes_the_product_and_matrix_on_the_named_trial_without_setting_the_companion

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

def mate : Fin 8 → Fin 8 := ![4,5,3,2,0,1,7,6]

def chooseE (i j : ℕ) : Expr :=
  .beside (bothE (.var 6) (.var i)) (bothE (.cross (.var 6)) (.var j))

def channel (offset k : ℕ) : Expr :=
  if h : k < 8 then chooseE (offset + k) (offset + (mate ⟨k,h⟩).val) else .blank

def wire : Wire twoModulators.dims :=
  (fun i => if i.val = 0 then .cross .blank else .var i.val,
   fun j => if j.val = 0 ∨ j.val = 9 then .var (2+j.val)
     else if j.val < 9 then channel 3 (j.val-1) else channel 12 (j.val-10))

def send : LocalWord := .single (.marks (0,0) (.wire twoModulators wire))
def result (s : Room) : Room := (s.1,runWire twoModulators.dims wire s.2)
def half (a : Pair) := jPhase (jPhase a)
def select (a : Pair) := if eight a.1 3 then a else half a

def picked (c x y : Bool) := (!(!c || !x)) || (!(!!c || !y))
def arrange (c : Bool) (v : Bool × (Fin 8 → Bool)) : Bool × (Fin 8 → Bool) :=
  (v.1,fun k => picked c (v.2 k) (v.2 (mate k)))

def future (C : NNReal) (b : Bool) (u v : LocalWord) : Prop :=
  ∀ q : WordFrom Fr gTwo, InClass C gTwo (launch b) ⟨q.1,u.append q.2⟩ ↔
    InClass C gTwo (launch b) ⟨q.1,v.append q.2⟩

/-- If an expression agrees on the two alternatives, does it also agree with the start? -/
def inheritsCell {dims : ℕ × ℕ} (x y z : APFMark.Listed.St dims) : Prop :=
  (∀ i, x.1 i = y.1 i → x.1 i = z.1 i) ∧ ∀ j, x.2 j = y.2 j → x.2 j = z.2 j

def inherits {g : Ctx} (x y z : St g) : Prop :=
  x.1 = y.1 ∧ x.1 = z.1 ∧ inheritsCell x.2 y.2 z.2

end Seeker.Fold296
