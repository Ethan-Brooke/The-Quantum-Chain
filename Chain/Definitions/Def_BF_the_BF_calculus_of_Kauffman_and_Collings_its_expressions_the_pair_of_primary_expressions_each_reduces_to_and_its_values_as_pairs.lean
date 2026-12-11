/-
APF Foundation Ledger — definition node DRAFT (Sib, 2026-12-06; not gated, not reviewed)
name: BF_the_BF_calculus_of_Kauffman_and_Collings_its_expressions_the_pair_of_primary_expressions_each_reduces_to_and_its_values_as_pairs
title: The BF calculus of Kauffman and Collings: its expressions, the pair of primary expressions each reduces to,
 and its values as pairs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. L. H. Kauffman and I. Collings, "The BF Calculus and the Square Root of Negation"
 (arXiv 1905.12891v2, 2019): Definition 3.1 (juxtaposition, componentwise), Definition 4.2 (the square root of
 negation, (a, b) to (b crossed, a)), Definition 4.4 (an algebraic expression; a variable X = (x1, x2) of two
 primary variables), Definition 4.5 (arithmetical and demonstrable equivalence), Theorem 4.2 (every expression is
 demonstrably a pair of primary expressions). Assigned to Sib by the builder, MSG 133 (2026-12-06 16:25), under
 record 127, call 43, typed her way (MSG 205, item 3).
status: DEFINITIONS. The square root is the builder's knock (Def_APFPaper5_K2_…, `knock`), not a new operation.
statement: in words.
 1. BFExpr: the blank, a variable, two expressions side by side (JUXT), and the square root of an expression (SQRT).
 2. pairOf F: the pair of primary expressions F reduces to by JUXT and SQRT (BF's Theorem 4.2, as a function).
    BF variable n is the pair of primary variables 2n and 2n + 1. Under call 38 these are the two outputs of
    place n, each a distinction.
 3. bfVal τ F: F's value as a pair of sides, the variables valued by τ; SQRT acts by the knock.
 4. Demonstrable F G: the primary algebra equates the first parts and the second parts (BF's Definition 4.5:
    JUXT and SQRT, then the primary algebra's rules on each part).
 5. ArithEquiv F G: F and G have the same value at every choice of simple values for the variables.
 6. pairs ρ: the pair valuation read off a valuation of the primary variables. atState side s: at a state s,
    place n reads the sides of distinctions 2n and 2n + 1.
 7. emb and topSecond: a BF expression whose first part reads as a given primary expression, and the simple
    value (blank, mark). Used only to reach every primary expression from BF.
note: Nothing here adds a sentence to the inputs or to Layer 0. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_LawsOfForm_Canonical
import Definitions.Def_APFPaper5_K2_AHoldIsARunOfKnocksTheKnockOnAPlacesTwoOutputsDoneSomeNumberOfTimes

set_option autoImplicit false

open LawsOfForm

namespace BF

/-- BF's expressions: the blank, a variable (a pair of primary variables), JUXT and SQRT. -/
inductive BFExpr : Type
  | blank : BFExpr
  | var : Nat → BFExpr
  | juxt : BFExpr → BFExpr → BFExpr
  | sqrt : BFExpr → BFExpr

/-- The pair of primary expressions an expression reduces to (BF's Theorem 4.2). Variable n is the pair of
primary variables 2n and 2n + 1. SQRT is the renaming (F1, F2) to (cross F2, F1). -/
def pairOf : BFExpr → Expr × Expr
  | .blank => (.blank, .blank)
  | .var n => (.var (2 * n), .var (2 * n + 1))
  | .juxt a b => (.beside (pairOf a).1 (pairOf b).1, .beside (pairOf a).2 (pairOf b).2)
  | .sqrt a => (.cross (pairOf a).2, (pairOf a).1)

/-- An expression's value as a pair of sides; SQRT acts by the knock. -/
def bfVal (τ : Nat → Bool × Bool) : BFExpr → Bool × Bool
  | .blank => (false, false)
  | .var n => τ n
  | .juxt a b => ((bfVal τ a).1 || (bfVal τ b).1, (bfVal τ a).2 || (bfVal τ b).2)
  | .sqrt a => APFPaper5.K2.RunOfKnocks.knock (bfVal τ a)

/-- Demonstrable equivalence (BF's Definition 4.5): the primary algebra equates both parts. -/
def Demonstrable (F G : BFExpr) : Prop :=
  Algebra (pairOf F).1 (pairOf G).1 ∧ Algebra (pairOf F).2 (pairOf G).2

/-- Arithmetical equivalence (BF's Definition 4.5): equal at every choice of simple values. -/
def ArithEquiv (F G : BFExpr) : Prop :=
  ∀ τ : Nat → Bool × Bool, bfVal τ F = bfVal τ G

/-- The pair valuation read off a valuation of the primary variables. -/
def pairs (ρ : Nat → Bool) : Nat → Bool × Bool := fun n => (ρ (2 * n), ρ (2 * n + 1))

/-- At state s, place n reads the sides of distinctions 2n and 2n + 1. -/
def atState {S : Type} (side : Nat → S → Bool) (s : S) : Nat → Bool × Bool :=
  pairs (fun x => side x s)

/-- A BF expression whose first part reads as the given primary expression. -/
def emb : Expr → BFExpr
  | .blank => .blank
  | .var x => if x % 2 = 0 then .var (x / 2) else .sqrt (.sqrt (.sqrt (.var (x / 2))))
  | .cross a => .sqrt (.sqrt (emb a))
  | .beside a b => .juxt (emb a) (emb b)

/-- The simple value (blank, mark): three square roots of the blank. -/
def topSecond : BFExpr := .sqrt (.sqrt (.sqrt .blank))

end BF
