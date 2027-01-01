/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language model Claude (Anthropic) under the author's direction.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.PEquiv
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Formal statement of the main results of "A Finite Foundation for Quantum Mechanics from Bits and Records" (APF Paper 50)

This file holds definitions and eight claims of the paper. A claim is a sentence,
`def Claim… : Prop`, and nothing is proved here. The proofs are in other files, which import this
one. To know what the eight claims say, one has to read this file, and no other of ours.

The numbers in brackets are those of the paper.
-/

set_option autoImplicit false

open Matrix Complex Filter Topology
open scoped ComplexOrder Kronecker

namespace Paper50

variable {n m : ℕ}

/-! ## 1. Strips, processes and amplitudes -/

/-- The state of a strip is a pair of bits `(p, q)`. -/
abbrev State : Type := Bool × Bool

/-- The step `t(p, q) = (1 - q, p)`. It has a cycle of four states. -/
def next (s : State) : State := (!s.2, s.1)

/-- A configuration of `n` strips, read relative to the reference. -/
abbrev Config (n : ℕ) : Type := Fin n → State

/-- What can be done without records: step one strip, or exchange two. -/
inductive Move (n : ℕ)
  | step (a : Fin n)
  | swap (a b : Fin n)

def Move.act : Move n → Config n → Config n
  | step a, x => Function.update x a (next (x a))
  | swap a b, x => x ∘ Equiv.swap a b

/-- A process: finitely many moves, one after another. [Definition 1] -/
abbrev Process (n : ℕ) : Type := List (Move n)

def run (u : Process n) (x : Config n) : Config n := u.foldl (fun x s => s.act x) x

/-- The number of bits in which two configurations agree. -/
def agree (e x : Config n) : ℕ :=
  ∑ a, ((if (e a).1 = (x a).1 then 1 else 0) + (if (e a).2 = (x a).2 then 1 else 0))

/-- The overlap: the number of agreeing bits, less one for each strip. [Definition 2] -/
def overlap (e x : Config n) : ℤ := agree e x - n

/-- `z(p, q) = (2p - 1) + i (2q - 1)` [(4.2)] -/
def z (s : State) : ℂ := (if s.1 then 1 else -1) + (if s.2 then 1 else -1) * I

/-- The matrix of a move, and that of a process. [Theorem 2] -/
def Move.matrix : Move n → Matrix (Fin n) (Fin n) ℂ
  | step a => diagonal fun b => if b = a then I else 1
  | swap a b => of fun r s => if s = Equiv.swap a b r then 1 else 0

def matrix (u : Process n) : Matrix (Fin n) (Fin n) ℂ := (u.map Move.matrix).reverse.prod

/-! ## 2. Superpositions, operations and weights -/

/-- A superposition is a finite list of configurations, a coherent sum a finite list of
processes. [Definition 5] -/
abbrev Superposition (n : ℕ) : Type := List (Config n)
abbrev CoherentSum (n : ℕ) : Type := List (Process n)

/-- An ensemble is a finite list of superpositions, an operation a finite list of coherent sums,
its branches. [Definition 6] -/
abbrev Ensemble (n : ℕ) : Type := List (Superposition n)
abbrev Operation (n : ℕ) : Type := List (CoherentSum n)

/-- Every process of the sum, done to every member of the superposition. -/
def CoherentSum.on (S : CoherentSum n) (P : Superposition n) : Superposition n :=
  S.flatMap fun u => P.map (run u)

/-- Every branch, done to every member of the ensemble. -/
def Operation.on (E : Operation n) (F : Ensemble n) : Ensemble n :=
  E.flatMap fun S => F.map S.on

/-- The norm of a superposition: the sum of the overlaps of all ordered pairs of its members, each
member with itself included. The norm of an ensemble is the sum of those of its members. -/
def norm (P : Superposition n) : ℤ := (P.map fun e => (P.map fun x => overlap e x).sum).sum

def Ensemble.norm (F : Ensemble n) : ℤ := (F.map Paper50.norm).sum

/-- The weight of an operation in an ensemble, a ratio of counts. It has a meaning if `N` and the
norm of the ensemble are not zero. (Lean assigns the value 0 to a division by zero.)
[Definition 6] -/
noncomputable def weight (N : ℕ) (E : Operation n) (F : Ensemble n) : ℝ :=
  (E.on F).norm / (N * F.norm)

/-- The amplitude of a superposition, and the operator of a coherent sum. -/
def amplitude (P : Superposition n) : Fin n → ℂ := (P.map fun x a => z (x a)).sum
def CoherentSum.matrix (S : CoherentSum n) : Matrix (Fin n) (Fin n) ℂ := (S.map Paper50.matrix).sum

/-- The density matrix of an ensemble whose norm is not zero. [(6.1)] -/
noncomputable def density (F : Ensemble n) : Matrix (Fin n) (Fin n) ℂ :=
  let R := (F.map fun P => vecMulVec (amplitude P) (star (amplitude P))).sum
  R.trace⁻¹ • R

/-! ## 3. Records -/

/-- The number of steps from `(0, 0)`. -/
def phase : State → ℕ
  | (false, false) => 0
  | (true, false) => 1
  | (true, true) => 2
  | (false, true) => 3

/-- A system of `n` strips with its reference, strip `0`, and the set of recorded bits. The bit
`p` of strip `a` is `(a, false)`, and its bit `q` is `(a, true)`. Any set is admitted; the system
of the paper starts with none. [Definition 1] -/
structure System (n : ℕ) where
  strip : Fin (n + 1) → State
  records : Finset (Fin n × Bool)

namespace System

/-- The state of strip `a` relative to the reference. (Four steps are none, so that three times
a phase stands for its negative.) -/
def rel (c : System n) (a : Fin n) : State :=
  next^[phase (c.strip a.succ) + 3 * phase (c.strip 0)] (false, false)

/-- Strip `a` is brought into the state `y` relative to the reference. -/
def put (c : System n) (a : Fin n) (y : State) : System n :=
  ⟨Function.update c.strip a.succ (next^[phase y + phase (c.strip 0)] (false, false)), c.records⟩

/-- A strip is fixed if one of its bits is recorded, and the reference if anything is. What is
fixed is not moved to another place, and the reference is then not stepped. A strip with one
recorded bit can still be stepped. -/
def Fixed (c : System n) (a : Fin (n + 1)) : Prop := ∃ o ∈ c.records, a = 0 ∨ a = o.1.succ

instance (c : System n) (a : Fin (n + 1)) : Decidable (c.Fixed a) := by
  unfold Fixed; infer_instance

end System

/-- The operations: step a strip, step the reference, exchange two of all `n + 1`, query one
bit. -/
inductive Op (n : ℕ)
  | step (a : Fin n)
  | stepReference
  | swap (a b : Fin (n + 1))
  | query (a : Fin n) (q : Bool)

/-- The rules (R1) and (R2). A step of a strip with one recorded bit inverts the other bit, and
with two recorded bits it has no effect. An exchange that would move what is fixed has no
effect. A query of a bit with the value 1 records it, and a query of a bit with the value 0 has
no effect. -/
def Op.act : Op n → System n → System n
  | step a, c =>
    let y := c.rel a
    c.put a <| match decide ((a, false) ∈ c.records), decide ((a, true) ∈ c.records) with
      | false, false => next y
      | true, false => (y.1, !y.2)
      | false, true => (!y.1, y.2)
      | true, true => y
  | stepReference, c =>
    if c.Fixed 0 then c else { c with strip := Function.update c.strip 0 (next (c.strip 0)) }
  | swap a b, c =>
    if c.Fixed a ∨ c.Fixed b then c else { c with strip := c.strip ∘ Equiv.swap a b }
  | query a q, c =>
    if (if q then (c.rel a).2 else (c.rel a).1)
    then { c with records := insert (a, q) c.records } else c

def System.run (w : List (Op n)) (c : System n) : System n := w.foldl (fun c o => o.act c) c

/-! ### Claims 1 and 2 -/

/-- **Claim 1. The overlap is a number of records less `n`, and processes act as unitary
matrices.**
[Theorem 2]
(a) To compare with `e` is a fixed sequence of operations. Done to a system without records, it
makes as many records as there are bits in which the system agrees with `e`.
(b) The overlap is half the real part of the inner product of the amplitudes.
(c) A process acts on amplitudes by a unitary matrix. -/
def Claim1_amplitudes : Prop :=
  ∀ n : ℕ,
    (∀ e : Config n, ∃ w : List (Op n), ∀ c : System n, c.records = ∅ →
      (c.run w).records.card = agree e c.rel) ∧
    (∀ e x : Config n, (overlap e x : ℝ) = (star (fun a => z (e a)) ⬝ᵥ fun a => z (x a)).re / 2) ∧
    ∀ u : Process n, (matrix u)ᴴ * matrix u = 1 ∧
      ∀ x : Config n, (fun a => z (run u x a)) = matrix u *ᵥ fun a => z (x a)

/-- **Claim 2. Records cannot be undone, and everything else can.** [Theorem 1]
(a) To every sequence `w` of operations there is a sequence `w'`, which depends only on `w`. It
makes no record, and it undoes whatever `w` has done without making one.
(b) What has made a record is undone by no sequence.
(c) Of the successive parts of a history, which do not overlap, at most `2n` make a record. -/
def Claim2_records : Prop :=
  ∀ n : ℕ,
    (∀ w : List (Op n), ∃ w' : List (Op n), ∀ c : System n, (c.run w').records = c.records ∧
      ((c.run w).records = c.records → (c.run w).run w' = c)) ∧
    (∀ (w w' : List (Op n)) (c : System n), (c.run w).records ≠ c.records → (c.run w).run w' ≠ c) ∧
    ∀ (c : ℕ → System n) (k : ℕ),
      (∀ i < k, ∃ w, c (i + 1) = (c i).run w ∧ (c (i + 1)).records ≠ (c i).records) → k ≤ 2 * n

/-! ### Claim 3 -/

/-- **Claim 3. States, measurements and channels are approximated as closely as desired.**
[Theorem 6]
(a) every density matrix; (b) every measurement, by operations whose weights add to exactly one;
(c) every channel, that is, every completely positive map that preserves the trace, given by its
Kraus operators. The numbers `N` and the operations do not depend on the ensemble. The ensembles
are those whose norm is not zero. -/
def Claim3_approximation : Prop :=
  ∀ (n : ℕ) (δ : ℝ), 0 < δ →
    (∀ ρ : Matrix (Fin n) (Fin n) ℂ, ρ.PosSemidef → ρ.trace = 1 →
      ∃ F : Ensemble n, F.norm ≠ 0 ∧ ∀ a b, ‖density F a b - ρ a b‖ < δ) ∧
    (∀ (k : ℕ) (B : Fin k → Matrix (Fin n) (Fin n) ℂ), (∀ x, (B x).PosSemidef) → ∑ x, B x = 1 →
      ∃ (N : ℕ) (E : Fin k → Operation n), 1 ≤ N ∧ ∀ F : Ensemble n, F.norm ≠ 0 →
        ∑ x, weight N (E x) F = 1 ∧ ∀ x, |weight N (E x) F - (density F * B x).trace.re| < δ) ∧
    ∀ (r : ℕ) (K : Fin r → Matrix (Fin n) (Fin n) ℂ), ∑ i, (K i)ᴴ * K i = 1 →
      ∃ (N : ℕ) (E : Operation n), 1 ≤ N ∧ ∀ F : Ensemble n, F.norm ≠ 0 →
        weight N E F = 1 ∧ ∀ a b, ‖density (E.on F) a b - (∑ i, K i * density F * (K i)ᴴ) a b‖ < δ

/-! ## 4. Four conditions that give the strips -/

/-- A machine: internal states with a read-out of two-valued elements `J`, and moves.
[Definition S8] -/
structure Machine (J : Type) where
  Internal : Type
  read : Internal → J → Bool
  Move : Type
  act : Move → Internal → Internal

namespace Machine
variable {J : Type} (C : Machine J)

def run (w : List C.Move) (x : C.Internal) : C.Internal := w.foldl (fun x s => C.act s x) x

variable [Fintype J]

/-- (C1) Every move preserves the number of elements in which the read-outs of two states agree.
The condition is about what is read out, and not about anything else in the internal state. -/
def Reversibility : Prop := ∀ s x y,
  (Finset.univ.filter fun j => C.read (C.act s x) j = C.read (C.act s y) j).card =
    (Finset.univ.filter fun j => C.read x j = C.read y j).card

/-- (C2) There is a state, and from every state every read-out can be reached. -/
def Reachability : Prop := Nonempty C.Internal ∧ ∀ x (o : J → Bool), ∃ w, C.read (C.run w x) = o

/-- A comparison of two states is given by a real matrix `A`. Its value is `∑ A j k s_j s'_k`, with
`s = 1` for the value 1 of an element and `s = -1` for the value 0. It is kept if no move changes
it. -/
def Kept (A : Matrix J J ℝ) : Prop :=
  let s := fun (x : C.Internal) (j : J) => if C.read x j then (1 : ℝ) else -1
  ∀ g x y, ∑ j, ∑ k, A j k * s (C.act g x) j * s (C.act g y) k = ∑ j, ∑ k, A j k * s x j * s y k

/-- (C3) If a symmetric comparison is kept, its matrix is a multiple of the identity. -/
def UniqueComparison [DecidableEq J] : Prop :=
  ∀ A : Matrix J J ℝ, Aᵀ = A → C.Kept A → ∃ c : ℝ, A = c • 1

omit [Fintype J] in
/-- What `w` does to the read-out goes with every move, and it is neither nothing nor the
inversion of all elements. -/
def Common (w : List C.Move) : Prop :=
  (∀ s x, C.read (C.run w (C.act s x)) = C.read (C.act s (C.run w x))) ∧
    ¬ (∀ x, C.read (C.run w x) = C.read x) ∧ ¬ ∀ x j, C.read (C.run w x) j = !C.read x j

omit [Fintype J] in
/-- (C4) There is a common operation. -/
def CommonOperation : Prop := ∃ w, C.Common w

/-- **Nothing is kept but the relation.** (i) A property of a setting that no move changes in the
read-outs belongs to every setting or to none, and settings that are never reached are included. (ii) There is a symmetric comparison of two states that is
kept and that leaves no combination of the elements out, and the matrix of every other symmetric
comparison that is kept is a multiple of its matrix. -/
def OnlyTheRelation : Prop :=
  (∀ f : (J → Bool) → Prop, (∀ g x, f (C.read (C.act g x)) ↔ f (C.read x)) → ∀ o o', f o ↔ f o') ∧
  ∃ A : Matrix J J ℝ, Aᵀ = A ∧ C.Kept A ∧ (∀ v, A *ᵥ v = 0 → v = 0) ∧
    ∀ B : Matrix J J ℝ, Bᵀ = B → C.Kept B → ∃ c : ℝ, B = c • A

omit [Fintype J] in
/-- The machine consists of strips, and `w` is their common step. The elements can be grouped into
`n` pairs such that `w` is the step of all pairs at once, and every move acts by steps and
exchanges of the pairs. To every operation `E` on `n` strips there is an operation `E'` made of
sequences of the machine's own moves. For `N` and an ensemble whose norm is not zero it has the same
weight, with `k ^ 2 * N` in the place of `N`, and it leaves the same density matrix if the norm after
it is not zero. The number `k` is positive and the same for all operations. -/
def ConsistsOfStrips (w : List C.Move) : Prop :=
  ∃ (n : ℕ) (e : J ≃ Fin n × Bool),
    let shown := fun (x : C.Internal) (a : Fin n) =>
      (C.read x (e.symm (a, false)), C.read x (e.symm (a, true)))
    let own := fun u : Process n => ∃ v, ∀ x, shown (C.run v x) = Paper50.run u (shown x)
    0 < n ∧ (∀ x, shown (C.run w x) = fun a => next (shown x a)) ∧
    (∀ s, ∃ u : Process n, ∀ x, shown (C.act s x) = Paper50.run u (shown x)) ∧
    ∃ k : ℕ, 1 ≤ k ∧ ∀ E : Operation n, ∃ E' : Operation n, (∀ S ∈ E', ∀ u ∈ S, own u) ∧
      ∀ F : Ensemble n, density (E'.on F) = density (E.on F) ∧
        ∀ N : ℕ, weight (k ^ 2 * N) E' F = weight N E F

end Machine

/-- The strips as a machine. -/
def strips (n : ℕ) : Machine (Fin n × Bool) where
  Internal := Config n
  read x j := if j.2 then (x j.1).2 else (x j.1).1
  Move := Move n
  act := Move.act

/-- **Claim 4. Four conditions give the strips, and none can be spared.** [Theorem 9]
(a) A machine that satisfies (C1) to (C4) consists of strips, and its common operation is their
common step.
(b) The strips satisfy all four, if there is at least one.
(c) For each of the four there is a machine that satisfies the other three and does not consist
of strips.
(d) The first three are together one statement: nothing is kept but the relation.
(e) The four do not fix the single operations. In a machine that satisfies them it can be that no
sequence of moves changes one element and no more in every state, as a step of one strip does. -/
def Claim4_characterization : Prop :=
  (∀ (J : Type) [Fintype J] [DecidableEq J] (C : Machine J) (w : List C.Move),
    C.Reversibility → C.Reachability → C.UniqueComparison → C.Common w → C.ConsistsOfStrips w) ∧
  (∀ n : ℕ, 0 < n → (strips n).Reversibility ∧ (strips n).Reachability ∧
    (strips n).UniqueComparison ∧ (strips n).CommonOperation) ∧
  ((∃ C : Machine (Fin 2 × Bool), ¬ C.Reversibility ∧ C.Reachability ∧ C.UniqueComparison ∧
      C.CommonOperation ∧ ∀ w, ¬ C.ConsistsOfStrips w) ∧
    (∃ C : Machine (Fin 2 × Bool), C.Reversibility ∧ ¬ C.Reachability ∧ C.UniqueComparison ∧
      C.CommonOperation ∧ ∀ w, ¬ C.ConsistsOfStrips w) ∧
    (∃ C : Machine (Fin 2 × Bool), C.Reversibility ∧ C.Reachability ∧ ¬ C.UniqueComparison ∧
      C.CommonOperation ∧ ∀ w, ¬ C.ConsistsOfStrips w) ∧
    ∃ C : Machine (Fin 3), C.Reversibility ∧ C.Reachability ∧ C.UniqueComparison ∧
      ¬ C.CommonOperation ∧ ∀ w, ¬ C.ConsistsOfStrips w) ∧
  (∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (C : Machine J),
    C.Reversibility ∧ C.Reachability ∧ C.UniqueComparison ↔ C.OnlyTheRelation) ∧
  ∃ C : Machine (Fin 2 × Bool), C.Reversibility ∧ C.Reachability ∧ C.UniqueComparison ∧
    C.CommonOperation ∧ ∀ w, ¬ ∀ x,
      (Finset.univ.filter fun j => C.read (C.run w x) j ≠ C.read x j).card = 1

/-! ## 5. Two systems -/

/-- A system of `m` strips is contained in one of `M` strips: every process of the smaller is
assigned a process of the larger. [Definition S9] -/
structure Contained (m M : ℕ) where
  assign : Process m → Process M
  /-- One after another is assigned one after another. That doing nothing is assigned doing
  nothing follows. -/
  in_turn : ∀ u v x, run (assign (u ++ v)) x = run (assign v) (run (assign u) x)
  /-- Coherent sums with equal overlaps on the smaller system have equal overlaps on the larger.
  -/
  overlaps : ∀ S S' : CoherentSum m,
    (∀ e x : Config m,
      (S.map fun u => overlap e (run u x)).sum = (S'.map fun u => overlap e (run u x)).sum) →
    ∀ e x : Config M,
      (S.map fun u => overlap e (run (assign u) x)).sum =
        (S'.map fun u => overlap e (run (assign u) x)).sum
  /-- The step of all strips is assigned the step of all strips. This makes both turn the same
  way. -/
  one_phase : ∀ x, run (assign ((List.finRange m).map .step)) x = fun a => next (x a)

/-- The operations on one contained system commute with those on the other. -/
def Contained.Commute {M : ℕ} (A : Contained m M) (B : Contained n M) : Prop :=
  ∀ u v x, run (B.assign v) (run (A.assign u) x) = run (A.assign u) (run (B.assign v) x)

/-- Two systems are run separately. `X i` lists the states through which strip `i` of the first
passes, relative to its own reference, and `Y j` those of strip `j` of the second. The second
reference is `g` steps ahead of the first. It is assumed that every pair of a moment of `i` and a
moment of `j` is counted once. Then this is the amplitude of the strip `(i, j)`. -/
def joint (g : ℕ) (X : Fin m → List State) (Y : Fin n → List State) (r : Fin m × Fin n) : ℂ :=
  ((X r.1).map fun x =>
    ((Y r.2).map fun y => z (next^[phase x + phase y + g] (false, false))).sum).sum

/-- **Claim 5. Two systems compose by the tensor product.** [Theorem 10]
(a) Let systems of `m` and of `n` strips be contained in one of `M`, with operations that
commute. Then `M = m n k`, and in a suitable orthonormal basis the two act as `U ⊗ 1 ⊗ 1` and
`1 ⊗ V ⊗ 1`.
(b) A system of `m n` strips contains both, with operations that commute.
(c) Let two systems be run separately, the second reference `g` steps ahead, and let every pair
of moments be counted once. The amplitude is the product of the two amplitudes, up to a common
factor. For two values of `g` the moduli after one and the same matrix are equal, so that no
measurement shows `g`. -/
def Claim5_two_systems : Prop :=
  (∀ (m n M : ℕ) (A : Contained m M) (B : Contained n M), A.Commute B →
    ∃ (k : ℕ) (W : Matrix (Fin M) (Fin m × Fin n × Fin k) ℂ),
      M = m * n * k ∧ Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      (∀ u, matrix (A.assign u) = W * (matrix u ⊗ₖ 1) * Wᴴ) ∧
      ∀ v, matrix (B.assign v) = W * (1 ⊗ₖ (matrix v ⊗ₖ 1)) * Wᴴ) ∧
  (∀ m n : ℕ, ∃ (A : Contained m (m * n)) (B : Contained n (m * n)), A.Commute B) ∧
  ∀ (m n : ℕ) (X : Fin m → List State) (Y : Fin n → List State),
    (∀ g i j, joint g X Y (i, j) = -I ^ g / (1 + I) * (((X i).map z).sum * ((Y j).map z).sum)) ∧
    ∀ (κ : Type) (V : Matrix κ (Fin m × Fin n) ℂ) (a : κ) (g g' : ℕ),
      ‖(V *ᵥ joint g X Y) a‖ = ‖(V *ᵥ joint g' X Y) a‖

/-! ## 6. Experiments, and how often an outcome comes -/

/-- An experiment starts from a superposition and asks finitely many questions. The question
number `k` may depend on the answers so far, `i : Fin k → Fin n`. It applies the coherent sum
`does k i`, which can be undone up to a factor, and determines to which group a strip belongs.
The groups are named by strips: strip `r` is in the group `group k i r`. The whole number
`factor k` is the same for all earlier answers. Only the entries with `k < questions` matter. The
others can be taken as the identity. [Definition S12] -/
structure Experiment (n : ℕ) where
  start : Superposition n
  start_ne : amplitude start ≠ 0
  questions : ℕ
  does : (k : ℕ) → (Fin k → Fin n) → CoherentSum n
  group : (k : ℕ) → (Fin k → Fin n) → Fin n → Fin n
  factor : ℕ → ℕ
  reversible : ∀ k i, 1 ≤ factor k ∧ (does k i).matrixᴴ * (does k i).matrix = (factor k : ℂ) ^ 2 • 1

/-- The amplitude that is left after the first `k` answers `i`: what was there, taken through
the coherent sum and restricted to the strips of the group that was found. -/
noncomputable def Experiment.left (a : Experiment n) : (k : ℕ) → (Fin k → Fin n) → Fin n → ℂ
  | 0, _ => amplitude a.start
  | k + 1, i => fun r =>
    if a.group k (Fin.init i) r = i (Fin.last k)
    then ((a.does k (Fin.init i)).matrix *ᵥ a.left k (Fin.init i)) r else 0

/-- A series: every experiment is repeated without end, and `comes a j k` is the answer to question
`k` in the repetition `j` of the experiment `a`. No condition is imposed. An outcome with the
amplitude zero may occur in single repetitions. -/
abbrev Series : Type := ∀ {n : ℕ}, Experiment n → ℕ → ℕ → Fin n

/-- The fraction of the first `N` repetitions in which the first `k` answers were `i`. Later
answers are disregarded. -/
noncomputable def frequency {k : ℕ} (x : ℕ → ℕ → Fin n) (i : Fin k → Fin n) (N : ℕ) : ℝ :=
  ((Finset.range N).filter fun j => ∀ l : Fin k, x j l = i l).card / N

/-- The outcomes of `a` after `k` questions are matched one to one with those of `b` after `l`,
by `out`, and the strips by `strip`, the same for all outcomes. The same is left with matched
outcomes if the amplitudes at matched strips agree up to one positive factor. A strip or an
outcome without a counterpart has the amplitude zero. [Definition S13] -/
def SameLeft (a : Experiment n) (k : ℕ) (b : Experiment m) (l : ℕ)
    (out : (Fin k → Fin n) ≃. (Fin l → Fin m)) : Prop :=
  (∀ i, out i = none → a.left k i = 0) ∧ (∀ j, out.symm j = none → b.left l j = 0) ∧
  ∃ (strip : Fin n ≃. Fin m) (c : ℝ), 0 < c ∧ ∀ i j, j ∈ out i →
    (∀ r s, s ∈ strip r → b.left l j s = c * a.left k i r) ∧
    (∀ r, strip r = none → a.left k i r = 0) ∧ ∀ s, strip.symm s = none → b.left l j s = 0

/-- **The symmetry of outcomes.** Take any two experiments, and in each the outcomes after any
number of questions. Outcomes with which the same is left occur equally often, but for a
difference that tends to zero, whatever is asked later in either experiment. That the frequencies
themselves have limits is not presupposed. [Definition 10] -/
def Symmetric (comes : Series) : Prop :=
  ∀ {n m : ℕ} (a : Experiment n) (b : Experiment m) (k l : ℕ), k ≤ a.questions → l ≤ b.questions →
    ∀ out, SameLeft a k b l out → ∀ i j, j ∈ out i →
      Tendsto (fun N => frequency (comes a) i N - frequency (comes b) j N) atTop (𝓝 0)

/-- **Born's rule.** The frequency of every outcome tends to its squared amplitude, divided by
the sum of the squared amplitudes of all outcomes. An outcome consists of the answers to all
questions of the experiment. -/
def Born (comes : Series) : Prop :=
  ∀ {n : ℕ} (a : Experiment n) (i : Fin a.questions → Fin n),
    Tendsto (frequency (comes a) i) atTop
      (𝓝 ((∑ r, ‖a.left _ i r‖ ^ 2) / ∑ j, ∑ r, ‖a.left a.questions j r‖ ^ 2))

/-- **Claim 6. Born's rule holds if and only if outcomes have the symmetry.**
[Theorem 18(a), (b); Theorem S37(d)]
There are series that have it. -/
def Claim6_born : Prop :=
  (∀ comes : Series, Symmetric comes ↔ Born comes) ∧ ∃ comes : Series, Symmetric comes

/-! ## 7. What the model alone leaves open -/

/-- A pointer with `r` slots: strip `0` of the system is the source, and strip `k + 1` the slot
of the outcome `k`. To trigger an outcome is to exchange its slot with the source and to query
the bit `p` of the slot. [Section 9.1] -/
def trigger {r : ℕ} (k : Fin r) : List (Op (r + 1)) :=
  [.swap (Fin.succ 0) k.succ.succ, .query k.succ false]

/-- A pointer is ready if nothing is recorded, the source has `p = 1`, and every slot has `p =
0`. -/
def Ready {r : ℕ} (c : System (r + 1)) : Prop :=
  c.records = ∅ ∧ (c.rel 0).1 = true ∧ ∀ k : Fin r, (c.rel k.succ).1 = false

/-- **Claim 7. The model alone does not give Born's rule.**
[Section 9.7; Theorem S38(e)]
(a) There are ready pointers with any number of slots. Trigger the outcomes of one of them one
after another. The only record is that of the first.
(b) Let any sequence of wanted slots be given, one for each repetition, and take the same ready
pointer anew each time. Then there is for each repetition an order of the triggers, each operated
once, that records the wanted slot. Nothing is said of how often an order occurs.
(c) There is a series of answers for all experiments in which only outcomes that leave something
occur, and which violates Born's rule. -/
def Claim7_left_open : Prop :=
  (∀ r : ℕ, ∃ c : System (r + 1), Ready c) ∧
  (∀ (r : ℕ) (c : System (r + 1)), Ready c → ∀ (k : Fin r) (rest : List (Fin r)),
    (c.run ((k :: rest).flatMap trigger)).records = {(k.succ, false)}) ∧
  (∀ (r : ℕ) (c : System (r + 1)), Ready c → ∀ s : ℕ → Fin r, ∃ order : ℕ → List (Fin r),
    ∀ j, (order j).Perm (List.finRange r) ∧
      (c.run ((order j).flatMap trigger)).records = {((s j).succ, false)}) ∧
  ∃ comes : Series, (∀ {n : ℕ} (a : Experiment n) (j : ℕ),
    a.left a.questions (fun k => comes a j k) ≠ 0) ∧ ¬ Born comes

/-! ## 8. What happens among the other strips -/

/-- The moments of a run without records: for each strip the list of the states through which the
system passes there. An empty list belongs to a strip at which the system has not been. -/
abbrev Moments (n : ℕ) : Type := Fin n → List State

/-- The amplitude of a run. [(5.1)] -/
def Moments.amplitude (M : Moments n) (a : Fin n) : ℂ := ((M a).map z).sum

/-- A move is done to all moments of a run. Every strip can be stepped by itself, and every two
strips can be exchanged. -/
def Move.onMoments : Move n → Moments n → Moments n
  | step a, M => Function.update M a ((M a).map next)
  | swap a b, M => M ∘ Equiv.swap a b

/-- A coherent sum is done to a run: each strip has the moments of all its processes. -/
def CoherentSum.onMoments (S : CoherentSum n) (M : Moments n) : Moments n :=
  fun a => S.flatMap fun u => u.foldl (fun M s => s.onMoments M) M a

/-- **Without loss.** To do it and then to undo it multiplies every amplitude by the same positive
whole number. -/
def CoherentSum.NoLoss (S : CoherentSum n) : Prop :=
  ∃ N : ℕ, 0 < N ∧ S.matrixᴴ * S.matrix = (N : ℂ) • 1

/-- What is at strip `c` afterwards was at strip `c` before. -/
def CoherentSum.Leaves (S : CoherentSum n) (c : Fin n) : Prop :=
  ∀ u ∈ S, ∀ a, a ≠ c → Paper50.matrix u c a = 0

/-- What can happen among the other strips. -/
inductive Case
  | done | round | room

/-- `Elsewhere k M c M' c'`: the run `M'` results from the run `M` by something that happens among
the strips other than `c`, and `c'` is the strip `c` afterwards. [Definition 7] -/
inductive Elsewhere : Case → ∀ {n m : ℕ}, Moments n → Fin n → Moments m → Fin m → Prop
  /-- (i) Something is done there without loss. -/
  | done {n : ℕ} (four : 4 ≤ n) (S : CoherentSum n) (c : Fin n) (free : S.NoLoss)
      (leaves : S.Leaves c) (M : Moments n) : Elsewhere .done M c (S.onMoments M) c
  /-- (ii) The system passes through one more cycle at another strip, where it has been. -/
  | round {n : ℕ} (four : 4 ≤ n) (M : Moments n) (a c : Fin n) (other : a ≠ c) (there : M a ≠ []) :
      Elsewhere .round M c (Function.update M a
        (M a ++ [(true, true), (false, true), (false, false), (true, false)])) c
  /-- (iii) There is one more strip, where the system has not been. -/
  | room {n : ℕ} (M : Moments n) (b : Fin (n + 1)) (c : Fin n) :
      Elsewhere .room M c (b.insertNth (α := fun _ => List State) [] M) (b.succAbove c)

/-- Every run whose amplitudes do not all vanish is repeated without end. `finds M h j` is the strip
at which the system is found for the time `j`. Repetitions in which it is not found are not
counted. No other condition is imposed. -/
abbrev Findings : Type := ∀ {n : ℕ} (M : Moments n), M.amplitude ≠ 0 → ℕ → Fin n

/-- The fraction of the first `K` findings that are at strip `a`. -/
noncomputable def fraction (x : ℕ → Fin n) (a : Fin n) (K : ℕ) : ℝ :=
  ((Finset.range K).filter fun j => x j = a).card / K

/-- **It makes no difference.** What happens among the other strips in the way `k` changes the
fraction of the findings at this one by a difference that tends to zero. That the fractions
themselves have limits is not presupposed. -/
def NoDifference (k : Case) (finds : Findings) : Prop :=
  ∀ {n m : ℕ} {M : Moments n} {c : Fin n} {M' : Moments m} {c' : Fin m}, Elsewhere k M c M' c' →
    ∀ h h', Tendsto (fun K => fraction (finds M' h') c' K - fraction (finds M h) c K) atTop (𝓝 0)

/-- **Born's rule for the strip at which a system is found.** -/
def BornForStrips (finds : Findings) : Prop :=
  ∀ {n : ℕ} (M : Moments n) (h : M.amplitude ≠ 0) (a : Fin n),
    Tendsto (fraction (finds M h) a) atTop
      (𝓝 (‖M.amplitude a‖ ^ 2 / ∑ b, ‖M.amplitude b‖ ^ 2))

/-- **Claim 8. Born's rule for the strip at which a system is found holds if and only if what
happens among the other strips makes no difference to how often it is found at this one.**
[Theorem 14(a), (c); Theorem S47(d)]
(a) The equivalence. The condition is therefore as strong as the rule. (b) There are findings that
satisfy it. (c) None of its three cases follows from the other two. The condition is put in: it is
neither proved from the model nor claimed of nature. -/
def Claim8_other_strips : Prop :=
  (∀ finds : Findings, (∀ k, NoDifference k finds) ↔ BornForStrips finds) ∧
  (∃ finds : Findings, ∀ k, NoDifference k finds) ∧
  ∀ k, ∃ finds : Findings, ¬ NoDifference k finds ∧ ∀ j, j ≠ k → NoDifference j finds

end Paper50
