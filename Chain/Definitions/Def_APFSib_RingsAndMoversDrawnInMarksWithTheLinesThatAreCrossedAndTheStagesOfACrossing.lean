/-
name: APFSib_RingsAndMoversDrawnInMarksWithTheLinesThatAreCrossedAndTheStagesOfACrossing
title: Rings and movers drawn in marks with the lines that are crossed and the stages of a crossing
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: cross, Force, Force.none, Ring, Lift, Lift.brings, Seen, Ring.seen, ringStep, liftStep, together, Form, Name, Lines, redraw, settle, quiet, shutAt, passAt, step, Out, on, ringRest, liftRest, rest, pair, ringShut, ringPassed, ringStopped, blind, liftShut, liftPassed, liftStopped, three, ownStage, moverStage, Settled, outOf, run, doesTo, Over. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_LawsOfForm_Modulator
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFSib.TheMoverDrawn

/-- a mark drawn round what stands side by side under it -/
def cross (l : List Bool) : Bool := !l.any id

/-- what a mover's lines bring to a ring: a set and a reset for the given side, for mark 3 and for mark 7 -/
structure Force where
  (Sa Ra S3 R3 S7 R7 : Bool)
  deriving DecidableEq

def Force.none : Force := ⟨false, false, false, false, false, false⟩

/-- a ring: the eight marks, the given side in two marks, and what its own knock takes -/
structure Ring where
  (s0 s1 s2 s3 s4 s5 s6 s7 a na ks kr q nq nk SA RA : Bool)
  deriving DecidableEq

/-- a mover at one ring: what it follows, kept in three pairs of marks, and the six it brings -/
structure Lift where
  (gsa gra ba nba gs3 gr3 b3 nb3 gs7 gr7 b7 nb7 np Sa Ra S3 R3 S7 R7 : Bool)
  deriving DecidableEq

def Lift.brings (l : Lift) : Force := ⟨l.Sa, l.Ra, l.S3, l.R3, l.S7, l.R7⟩

/-- what a mover reads of the ring it follows: the given side, mark 3 and mark 7, each with its cross -/
structure Seen where
  (a na s3 s2 s7 s6 : Bool)
  deriving DecidableEq

def Ring.seen (x : Ring) : Seen := ⟨x.a, x.na, x.s3, x.s2, x.s7, x.s6⟩

/-- every mark of a ring redrawn once. `shut`, `pass`: the two lines of its own knock. `f`: what the movers bring -/
def ringStep (shut pass : Bool) (f : Force) (x : Ring) : Ring where
  s0 := cross [x.a, x.s7]
  s1 := cross [x.s0, x.s2]
  s2 := cross [x.s0, x.s3, f.S3]
  s3 := cross [x.s2, x.s4, f.R3]
  s4 := cross [x.a, x.s6]
  s5 := cross [x.s4, x.s3]
  s6 := cross [x.s1, x.s7, f.S7]
  s7 := cross [x.s6, x.s5, f.R7]
  a := cross [x.na, x.RA, f.Ra]
  na := cross [x.a, x.SA, f.Sa]
  ks := cross [shut, x.a]
  kr := cross [shut, x.na]
  q := cross [x.nq, x.kr]
  nq := cross [x.q, x.ks]
  nk := cross [pass]
  SA := cross [x.nk, x.nq]
  RA := cross [x.nk, x.q]

/-- every mark of a mover redrawn once. `v`: what it reads -/
def liftStep (shut pass : Bool) (v : Seen) (l : Lift) : Lift where
  gsa := cross [shut, v.na]
  gra := cross [shut, v.a]
  ba := cross [l.nba, l.gra]
  nba := cross [l.ba, l.gsa]
  gs3 := cross [shut, v.s2]
  gr3 := cross [shut, v.s3]
  b3 := cross [l.nb3, l.gr3]
  nb3 := cross [l.b3, l.gs3]
  gs7 := cross [shut, v.s6]
  gr7 := cross [shut, v.s7]
  b7 := cross [l.nb7, l.gr7]
  nb7 := cross [l.b7, l.gs7]
  np := cross [pass]
  Sa := cross [l.np, l.nba]
  Ra := cross [l.np, l.ba]
  S3 := cross [l.np, l.nb3]
  R3 := cross [l.np, l.b3]
  S7 := cross [l.np, l.nb7]
  R7 := cross [l.np, l.b7]

variable {N m : ℕ}

/-- what several movers bring, side by side -/
def together (f : Fin m → Force) : Force :=
  ⟨decide (∃ j, (f j).Sa = true), decide (∃ j, (f j).Ra = true), decide (∃ j, (f j).S3 = true), decide (∃ j, (f j).R3 = true),
    decide (∃ j, (f j).S7 = true), decide (∃ j, (f j).R7 = true)⟩

/-- the form: rings side by side, and each mover at each ring -/
abbrev Form (N m : ℕ) : Type := Fin N → Ring × (Fin m → Lift)

/-- a step's name: the own knock of a ring, or a mover -/
abbrev Name (N m : ℕ) : Type := Fin N ⊕ Fin m

/-- the lines: which are marked -/
structure Lines (N m : ℕ) where
  shut : Name N m → Bool
  pass : Name N m → Bool

variable (τ : Fin m → Equiv.Perm (Fin N))

/-- every mark of the form redrawn once. Mover `j` at ring `r` reads ring `τ j r` -/
def redraw (L : Lines N m) (x : Form N m) : Form N m := fun r =>
  (ringStep (L.shut (.inl r)) (L.pass (.inl r)) (together fun j => ((x r).2 j).brings) (x r).1,
    fun j => liftStep (L.shut (.inr j)) (L.pass (.inr j)) (x (τ j r)).1.seen ((x r).2 j))

/-- let it settle: twelve redrawings, which is enough (`each_crossing_settles`) -/
def settle (L : Lines N m) (x : Form N m) : Form N m := (redraw τ L)^[12] x

/-- all lines at rest -/
def quiet : Lines N m := ⟨fun _ => false, fun _ => false⟩

/-- the first gate shut -/
def shutAt (ℓ : Name N m) : Lines N m := ⟨fun k => decide (k = ℓ), fun _ => false⟩

/-- the first gate shut and the second open -/
def passAt (ℓ : Name N m) : Lines N m := ⟨fun k => decide (k = ℓ), fun k => decide (k = ℓ)⟩

/-- **A step:** shut, pass, stop, open. Two lines, each crossed and crossed back, one crossing at a time, each let settle. -/
def step (ℓ : Name N m) (x : Form N m) : Form N m :=
  settle τ quiet (settle τ (shutAt ℓ) (settle τ (passAt ℓ) (settle τ (shutAt ℓ) x)))

/-- a ring's two outputs, marks 3 and 7 -/
abbrev Out : Type := Bool × Bool

/-- one knock on: mark 7 turned over to mark 3, mark 3 to mark 7 -/
def on (p : Out) : Out := (!p.2, p.1)

/-- the ring at rest with these outputs -/
def ringRest (p : Out) : Ring :=
  let a := p.1 == p.2
  { s0 := !(a || p.2), s1 := !(!(a || p.2) || !p.1), s2 := !p.1, s3 := p.1, s4 := !(a || !p.2), s5 := !(!(a || !p.2) || p.1), s6 := !p.2, s7 := p.2,
    a := a, na := !a, ks := !a, kr := a, q := !a, nq := a, nk := true, SA := false, RA := false }

/-- a mover at rest, having followed a ring with these outputs -/
def liftRest (p : Out) : Lift :=
  let a := p.1 == p.2
  { gsa := a, gra := !a, ba := a, nba := !a, gs3 := p.1, gr3 := !p.1, b3 := p.1, nb3 := !p.1, gs7 := p.2, gr7 := !p.2, b7 := p.2, nb7 := !p.2,
    np := true, Sa := false, Ra := false, S3 := false, R3 := false, S7 := false, R7 := false }

/-- the whole form at rest, told by its rings' outputs alone -/
def rest (p : Fin N → Out) : Form N m := fun r => (ringRest (p r), fun j => liftRest (p (τ j r)))

/-- a ring whose own lines are worked, and a mover that follows it -/
def pair (shut pass : Bool) (z : Ring × Lift) : Ring × Lift := (ringStep shut pass .none z.1, liftStep false false z.1.seen z.2)

def ringShut (p : Out) : Ring := (ringStep true false .none)^[12] (ringRest p)

def ringPassed (p : Out) : Ring := (ringStep true true .none)^[12] (ringShut p)

def ringStopped (p : Out) : Ring := (ringStep true false .none)^[12] (ringPassed p)

def blind : Seen := ⟨false, false, false, false, false, false⟩

def liftShut (q : Out) : Lift := (liftStep true false blind)^[12] (liftRest q)

def liftPassed (q : Out) : Lift := (liftStep true true blind)^[12] (liftShut q)

def liftStopped (q : Out) : Lift := (liftStep true false blind)^[12] (liftPassed q)

/-- a mover at work on a ring, the ring, and another mover that follows that ring -/
def three (pass : Bool) (z : Lift × Ring × Lift) : Lift × Ring × Lift :=
  (liftStep true pass blind z.1, ringStep false false z.1.brings z.2.1, liftStep false false z.2.1.seen z.2.2)

/-- the form while ring `r₀` works its own lines -/
def ownStage (r₀ : Fin N) (p : Fin N → Out) (c : Ring) (l : Lift) : Form N m :=
  fun r => (if r = r₀ then c else ringRest (p r), fun j => if τ j r = r₀ then l else liftRest (p (τ j r)))

/-- the form while mover `j₀` is worked -/
def moverStage (j₀ : Fin m) (p : Fin N → Out) (A : Out → Lift) : Form N m := fun r => (ringRest (p r), fun j => if j = j₀ then A (p r) else liftRest (p (τ j r)))

/-- a form is settled when, with every line at rest, redrawing it changes nothing -/
def Settled (x : Form N m) : Prop := redraw τ quiet x = x

/-- a ring's outputs in a form -/
def outOf (x : Form N m) (r : Fin N) : Out := ((x r).1.s3, (x r).1.s7)

/-- a run of steps, first done first -/
def run (w : List (Name N m)) (x : Form N m) : Form N m := w.foldl (fun y ℓ => step τ ℓ y) x

/-- what a step does to the outputs -/
def doesTo (ℓ : Name N m) (p : Fin N → Out) : Fin N → Out :=
  match ℓ with
  | .inl r => Function.update p r (on (p r))
  | .inr j => p ∘ τ j

/-- after so many redrawings, one more changes nothing -/
def Over (L : Lines N m) (x : Form N m) : Prop := redraw τ L (settle τ L x) = settle τ L x

end APFSib.TheMoverDrawn
