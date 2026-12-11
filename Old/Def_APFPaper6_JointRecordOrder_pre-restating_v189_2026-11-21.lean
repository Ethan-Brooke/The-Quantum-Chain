/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_JointRecordOrder
title: Joint records between neighbouring contexts on a line: what it is for two of them to share a context, for a context to be party to one, and for one to follow another by a given number of steps; the regular pattern in which every context makes one joint record at a time, alternately with each neighbour; and, for contexts on a grid, being at most a number of hops away, handing on, and the quarter turn of the grid
inputs_revision: 2026-11-18.3 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-19 05:21 HST: "Proceed - read paper 6 first, and paper 3 also". Paper 3 v3.23,
 the lemma on irreversibility (1622-1650: an interaction commits capacity at both interfaces at once, and no
 observer at one of them can free it) and 1456-1470 ("A joint line billed at two or more interfaces ... is
 one fact spanning billing loci: L_irr's simultaneity object, a record"); 1693 ("the order in which
 commitments are made is time itself. Each selection event adds one step to that order"). Paper 6
 Supplement v2.26, 1076-1080 (capacity overflow gives multiple loci; "the independent interfaces are the
 spatial points"; the order of irreversible records gives the cones) and 372-374 (the imported monogamy
 lemma: at saturation each anchor carries at most one independent obligation). Paper 0 v6.3.2, 3492
 ("a finite coordination throughput ... and an irreversible record order"). The author, 2026-11-14:
 "jointness stops at pairs" (RULING_jointness_stops_at_pairs_2026-11-14).
standing: SUPPLIED. Bare data. It meets no declared form and is not derived from the eight. This seat's
 choices: the contexts stand on a line; a joint record is between two neighbouring contexts and no more;
 in the regular pattern each context is party to exactly one joint record at each layer, alternately with
 its left and right neighbour. That a record of the papers is joint between two interfaces is the papers'.
 That it is between neighbours, and the regular pattern, are not.
statement: for records with a bond (the record is joint between the context numbered by its bond and the
 next one): SharesContext says two records' bonds are the same or next to each other. PartyTo c e says the
 context c is one of the two of e. ChainOf step n e f says f is reached from e in n steps of the relation
 step. In the regular pattern a record is a pair of whole numbers; layer is their sum, bond their
 difference, and next e f says f is the next record of one of the two contexts of e. For contexts on a
 grid (pairs of whole numbers): AtMostHops n a b says b is reached from a in at most n steps along rows and
 columns, written as four inequalities; HandsOn a b says b is a or next to a; gridTurn is the quarter turn.
-/
import Mathlib.Order.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.JointRecords

/-- Two joint records on a line share a context: their bonds are the same or next to each other. -/
def SharesContext {E : Type*} (bond : E → ℤ) (e f : E) : Prop :=
  bond f = bond e ∨ bond f = bond e + 1 ∨ bond f + 1 = bond e

/-- The context `c` is one of the two contexts the record `e` is joint between. -/
def PartyTo {E : Type*} (bond : E → ℤ) (c : ℤ) (e : E) : Prop :=
  c = bond e ∨ c = bond e + 1

/-- `f` is reached from `e` in `n` steps. -/
inductive ChainOf {E : Type*} (step : E → E → Prop) : ℕ → E → E → Prop
  | refl (e : E) : ChainOf step 0 e e
  | tail {n : ℕ} {e f g : E} : ChainOf step n e f → step f g → ChainOf step (n + 1) e g

/-- The layer of a record of the regular pattern. -/
def layer (e : ℤ × ℤ) : ℤ := e.1 + e.2

/-- The bond of a record of the regular pattern: it is joint between this context and the next. -/
def bond (e : ℤ × ℤ) : ℤ := e.1 - e.2

/-- `f` is the next record of one of the two contexts of `e`. -/
def next (e f : ℤ × ℤ) : Prop :=
  f = (e.1 + 1, e.2) ∨ f = (e.1, e.2 + 1)

/-- `b` is at most `n` hops from `a` on a grid of contexts, stepping along rows and columns. -/
def AtMostHops (n : ℤ) (a b : ℤ × ℤ) : Prop :=
  (b.1 - a.1) + (b.2 - a.2) ≤ n ∧ (b.1 - a.1) - (b.2 - a.2) ≤ n ∧
    (a.1 - b.1) + (b.2 - a.2) ≤ n ∧ (a.1 - b.1) - (b.2 - a.2) ≤ n

/-- A joint record on a grid hands on from a context to the same context or one next to it. -/
def HandsOn (a b : ℤ × ℤ) : Prop := AtMostHops 1 a b

/-- A quarter turn of the grid of contexts. -/
def gridTurn (a : ℤ × ℤ) : ℤ × ℤ := (-a.2, a.1)

end APFPaper6.JointRecords
