/-
APF Foundation Ledger — private research, Seeker 207
name: APFSeeker_ACommonKnockAtTheSevenAddressArrivalAndTheFourEntryReadingOfItsReturn
title: A fixed four position reading and a native two ring intervention before the midpoint writer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 205 and 206, Builder pass 760 and record 123.
statement: A fixed four position reading and a native two ring intervention before the midpoint writer. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_joint_executes_the_joining_hold_and_classifies_every_lesser_joining_on_its_two_outputs
import Theorems.Thm_APFSeeker_the_joint_field_is_a_product_exactly_when_one_of_the_two_terms_is_zero

set_option autoImplicit false

namespace Seeker.Mass207

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Interface149 (eight)
open Seeker.Time185 Seeker.Frame194
open APFPaper6.TurnRule3 (Num4)
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Mass206 Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204
open Seeker.Joint205
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickSecond madePairF gainPair)
open APFPaper6.TurnRule3 (V3)
open Seeker.Kept198 (word applyWire W runsWire)
open Seeker.Knock132 (after nativeWord)
open LawsOfForm
open APFOne.DiracWalk Matrix
open scoped ComplexConjugate

def oppositeSite : V3 := ⟨1,1,-1⟩

/-- The two diagonal entries followed by the two ordered crossed entries. -/
def square (F : JField) : Column :=
  split ![((F hub hub).1.r : ℂ), ((F oppositeSite oppositeSite).1.r : ℂ)]
    ![Complex.I * (F hub oppositeSite).1.x, Complex.I * (F oppositeSite hub).1.x]

def answer (u v : ℂ) : Column :=
  split ![v-u,v-u] ![-Complex.I*(u+v),Complex.I*(u+v)]

noncomputable def freq := yP (-(Real.pi/2))

def phasePair (alt : Bool) : Pair := if alt then (2,2) else (1,2)

/-- The setting is an offered native mark wire and is independent of both incoming numbers. -/
def fixedCell (v : Bool) : Expr := if v then .cross .blank else .blank

def cellAt (p : Fin 4) (n : ℕ) : Bool :=
  if n = 0 then Interface149.input p else eight p ⟨(n-1)%8, by omega⟩

def loadPair (a : Pair) : W :=
  (fun _ => .cross .blank,fun i =>
    fixedCell (if i.val < 9 then cellAt a.1 i.val else cellAt a.2 (i.val-9)))

def intervening (a : Pair) := bothWord (word (loadPair a))

def prepared (a : Pair) (x : Room) := applyWire (loadPair a) x

def struck (a : Pair) (x : Room) := both (prepared a x)

def stage (a : Pair) (b : Option Bool) := (Fixed204.whole b).append (intervening a)
def flight (a : Pair) (b : Option Bool) := (stage a b).append combine
def tested (a : Pair) (b : Option Bool) := (flight a b).append detect

def charged (C : NNReal) (s : Bool) (w : LocalWord) (x : Room)
    (K : Finset (Rec gTwo)) (n : ℕ) : Prop :=
  Executes step w (launch s) x ∧ charge w = K ∧
  (∀ ε, Price086.bill86 ε w = n * ε) ∧
  (InClass C gTwo (launch s) ⟨gTwo,w⟩ ↔ (n : NNReal) ≤ cap C gTwo) ∧
  (∀ {k : Ctx} (v : Word Fr gTwo k), InClass C gTwo (launch s) ⟨k,w.append v⟩ ↔
    (∃ y, Executes step v x y) ∧ calibration gTwo (K ∪ charge v) ≤ cap C gTwo)

end Seeker.Mass207
