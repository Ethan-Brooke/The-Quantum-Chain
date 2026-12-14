/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-13; not gated, not reviewed, not proposed for landing)
name: APFSib_NetworksOfMarksWhatTheChainAsksOfARingAndTheCountsTwoKnocksOn
title: Networks of marks, each a cross over any set of things; what the chain asks of a ring (it halves, two marks
 read it in quarter turns, one mark turns at a time, and the half turn is a renaming); and the counts two knocks on
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences are read from FOUNDATION_INPUTS 2026-12-13.1; none is used here.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 16:20 Pacific, "need to finish this - lets proceed" (a direction; not a
 ruling), on whether the eight marks of the modulator are derived. The conditions are those of Sib 424
 (12 December), there asked by SAT (search/smallest_modulator.py, search/half_turn_symmetry_search.py).
status: SUPPLIED definitions, of this seat's. What is claimed of them is proved in the theorem files.
statement: in words.
 1. Net n: n marks; each mark is a cross over a set of things, each thing the input (none) or a mark. Any set,
    of any size, the empty set too, so crosses over two things (E4's) and over three (page 68's) are cases.
 2. valueOf, cross, step, run: a mark is marked exactly when nothing it holds is marked; the step turns every
    mark to its cross at once (the archive's settle); run is the step done again and again.
 3. inputAt c: held state c is held with the input unmarked for c = 0, 2 and marked for c = 1, 3.
 4. Halves (A): four held states; a knock (the input crossed) runs each to the next, and some mark changes at
    every second knock.
 5. ReadByTwo (B): two marks take four different pairs of values on the four held states.
 6. QuarterTurns (Q): at each knock at most one of the two changes (with B, exactly one: the knock as i).
 7. OneAtATime (C): in every step of every knock at most one mark turns.
 8. HalfTurn (S): a renaming of the marks keeps the wiring and takes each held state to the one two knocks on.
 9. SameCountsTwoKnocksOn: for every way a mark can read on the four held states, as many marks read it so as
    read it two knocks on. This is what of S the proof of the least uses.
 10. relabelNet: a network with its marks renamed.
 11. PointHolds: at a state and input, the marks a step turns are exactly the one named (or none).
 12. e4Net: the archive's eightStep (E4, page 66) as a network: mark 0 holds the input and 7, 1 holds 0 and 2,
     2 holds 0 and 3, 3 holds 2 and 4, 4 holds the input and 6, 5 holds 4 and 3, 6 holds 1 and 7, 7 holds 6
     and 5. The theorem file shows its step is eightStep.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Logic.Equiv.Option
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false

namespace APFSib.EightMarks

/-- 1. A network of `n` marks: each mark is a cross over a set of things, the input (`none`) or a mark. -/
abbrev Net (n : ℕ) : Type := Fin n → Finset (Option (Fin n))

/-- 2. The value of a thing, at an input and a state. -/
def valueOf {n : ℕ} (a : Bool) (z : Fin n → Bool) : Option (Fin n) → Bool
  | none => a
  | some k => z k

/-- 2. A mark's cross: marked exactly when nothing it holds is marked. -/
def cross {n : ℕ} (w : Net n) (a : Bool) (z : Fin n → Bool) (i : Fin n) : Bool :=
  decide (∀ s ∈ w i, valueOf a z s = false)

/-- 2. The step: every mark turned to its cross at once. -/
def step {n : ℕ} (w : Net n) (a : Bool) (z : Fin n → Bool) : Fin n → Bool := cross w a z

/-- 2. The step done `t` times. -/
def run {n : ℕ} (w : Net n) (a : Bool) (z : Fin n → Bool) (t : ℕ) : Fin n → Bool := (step w a)^[t] z

/-- 3. The input at which held state `c` is held. -/
def inputAt (c : Fin 4) : Bool := decide (c.val % 2 = 1)

/-- 4. A: it halves. -/
def Halves {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool) : Prop :=
  (∀ c, step w (inputAt c) (h c) = h c) ∧
  (∀ c, ∃ T, run w (inputAt (c + 1)) (h c) T = h (c + 1)) ∧
  (∃ o, h 2 o ≠ h 0 o ∧ h 3 o ≠ h 1 o)

/-- 5. B: two marks read the four held states. -/
def ReadByTwo {n : ℕ} (h : Fin 4 → Fin n → Bool) (p q : Fin n) : Prop :=
  p ≠ q ∧ ∀ c d : Fin 4, c ≠ d → (h c p, h c q) ≠ (h d p, h d q)

/-- 6. Q: at each knock at most one of the two reading marks changes. -/
def QuarterTurns {n : ℕ} (h : Fin 4 → Fin n → Bool) (p q : Fin n) : Prop :=
  ∀ c : Fin 4, h (c + 1) p = h c p ∨ h (c + 1) q = h c q

/-- 7. C: in every step of every knock at most one mark turns. -/
def OneAtATime {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool) : Prop :=
  ∀ c : Fin 4, ∀ t : ℕ, (Finset.univ.filter fun i =>
    run w (inputAt (c + 1)) (h c) (t + 1) i ≠ run w (inputAt (c + 1)) (h c) t i).card ≤ 1

/-- 8. S: the half turn is a renaming of the drawing. -/
def HalfTurn {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), (∀ i, w (σ i) = (w i).map (Equiv.optionCongr σ).toEmbedding) ∧
    ∀ c i, h (c + 2) (σ i) = h c i

/-- 9. The counts two knocks on. -/
def SameCountsTwoKnocksOn {n : ℕ} (h : Fin 4 → Fin n → Bool) : Prop :=
  ∀ P : Fin 4 → Bool, (Finset.univ.filter fun i => (fun c => h c i) = P).card =
    (Finset.univ.filter fun i => (fun c => h (c + 2) i) = P).card

/-- 10. A network with its marks renamed by `τ`: new mark `j` is old mark `τ.symm j`. -/
def relabelNet {n : ℕ} (τ : Equiv.Perm (Fin n)) (w : Net n) : Net n :=
  fun j => (w (τ.symm j)).map (Equiv.optionCongr τ).toEmbedding

/-- 11. At state `z` and input `a`, the step turns mark `e` and no other (or none, if `e` is none). -/
def PointHolds {n : ℕ} (w : Net n) (z : Fin n → Bool) (a : Bool) (e : Option (Fin n)) : Prop :=
  ∀ i, cross w a z i = xor (z i) (decide (e = some i))

/-- 12. E4, the archive's eightStep, as a network. -/
def e4Net : Net 8 := fun i =>
  match i.val with
  | 0 => {none, some 7}
  | 1 => {some 0, some 2}
  | 2 => {some 0, some 3}
  | 3 => {some 2, some 4}
  | 4 => {none, some 6}
  | 5 => {some 4, some 3}
  | 6 => {some 1, some 7}
  | _ => {some 6, some 5}

/-- 12. Conditions A, B, Q, C and S together, for some held states and reading marks. -/
def MeetsAll {n : ℕ} (w : Net n) : Prop :=
  ∃ h : Fin 4 → Fin n → Bool, ∃ p q : Fin n,
    Halves w h ∧ ReadByTwo h p q ∧ QuarterTurns h p q ∧ OneAtATime w h ∧ HalfTurn w h

end APFSib.EightMarks
