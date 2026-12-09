/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-06; not gated, not reviewed)
name: APFClosedWorld_AHeldPlaceItsTwoOutputsMovedByTheKnockAndTheirReadingsAtEveryStepAsItsContinuationProfile
title: A held place: a raw substrate, a step, and two outputs that the step moves by the knock; the readings of
 the outputs at every step as B01's continuation profile; the two outputs as variables 0 and 1 of the primary
 algebra; and a form for every way of reading the pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Record 127 (2026-12-06 16:15): call 38 (a distinction read as a variable, its value at
 a state the side the state lies on), call 40 (I2, for phase D: the occupant of a context is the form its marks
 make), call 42 (I4 as a reading: closure is B01's second sentence read through the mark). Record 122 and row 454:
 a hold is the occupant's own step of re-entry, a run of knocks on a place's two outputs (knock, from
 Def_APFPaper5_K2_AHoldIsARunOfKnocks…). B01 as typed: Def_APF_B01_DeclaredInput (APFB01.PhysicalState,
 APFB01.Descends). The primary algebra: Def_LawsOfForm_Algebra and _Canonical.
status: DEFINITIONS for phase D of the restructure plan of 2026-12-06 13:24. Supplied world, not derived.
statement: in words.
 1. HeldPlace X: a step on X and two outputs out : X → Bool × Bool, with out (step x) = knock (out x). Call 40
    is read here as: the place's marks are its two outputs, and nothing else of X is a mark.
 2. read P t i x: output i (false the first, true the second) at step t from x.
 3. profile P x: call 42's reading of B01's continuation profile at the place: for each step t, output i and
    value v, the proposition that output i reads v at step t.
 4. outVal p: the two outputs as variables 0 and 1 (call 38).
 5. lit, minterm, sel, formOf g: the primary-algebra form that reads g on the pair (a sum of minterms).
 6. hiddenPlace: the control world for call 40: a third component no output reads.
note: The world is the knock on two outputs and nothing more; rests, records, many places, cost and the sum are
 not in it. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APF_B01_DeclaredInput
import Definitions.Def_LawsOfForm_Canonical
import Definitions.Def_APFPaper5_K2_AHoldIsARunOfKnocksTheKnockOnAPlacesTwoOutputsDoneSomeNumberOfTimes

set_option autoImplicit false

namespace APFClosedWorld

open APFPaper5.K2.RunOfKnocks
open LawsOfForm

/-- A held place: a raw substrate `X`, a step, and two outputs; the step moves the outputs by the knock
(record 122, row 454). -/
structure HeldPlace (X : Type) where
  step : X → X
  out : X → Bool × Bool
  step_is_knock : ∀ x : X, out (step x) = knock (out x)

/-- Output `i` (false: the first; true: the second) read at step `t` from `x`. -/
def HeldPlace.read {X : Type} (P : HeldPlace X) (t : Nat) (i : Bool) (x : X) : Bool :=
  if i then (P.out (P.step^[t] x)).2 else (P.out (P.step^[t] x)).1

/-- Call 42's reading of B01's continuation profile at a held place: what each output reads at each step. -/
def HeldPlace.profile {X : Type} (P : HeldPlace X) (x : X) : Nat × Bool × Bool → Prop :=
  fun p => P.read p.1 p.2.1 x = p.2.2

/-- Call 38: the two outputs as variables 0 and 1 of the primary algebra. -/
def outVal (p : Bool × Bool) : Nat → Bool := fun n => if n = 0 then p.1 else p.2

/-- A variable or its crossing. -/
def lit (n : Nat) (b : Bool) : Expr := if b then Expr.cross (Expr.var n) else Expr.var n

/-- The form marked exactly where the two outputs read the pair `p`. -/
def minterm (p : Bool × Bool) : Expr := Expr.cross (Expr.beside (lit 0 p.1) (lit 1 p.2))

/-- A form, or the blank. -/
def sel (b : Bool) (e : Expr) : Expr := if b then e else Expr.blank

/-- The form that reads `g` on the two outputs: the minterms of the pairs where `g` holds, side by side. -/
def formOf (g : Bool × Bool → Bool) : Expr :=
  Expr.beside
    (Expr.beside (sel (g (false, false)) (minterm (false, false))) (sel (g (false, true)) (minterm (false, true))))
    (Expr.beside (sel (g (true, false)) (minterm (true, false))) (sel (g (true, true)) (minterm (true, true))))

/-- The control world for call 40: a held place whose states carry a third component that no output reads. -/
def hiddenPlace : HeldPlace (Bool × (Bool × Bool)) where
  step := fun x => (x.1, knock x.2)
  out := fun x => x.2
  step_is_knock := fun _ => rfl

end APFClosedWorld
