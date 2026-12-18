/-
APF Foundation Ledger — definition node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_ADrawingOfCrossesItsConnectionsWhatItsMarksTellApartAndItsPrice
title: A drawing of crosses, its connections, what its marks tell apart, and its price
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 09:54: "can we connect fewest connections to cheapest?"; 10:05: "derive it".
 Record 215 (fewest connections; a connection is a directed incoming contact at a gate, the drive's included,
 counted once per receiving gate, Seeker 195 §4). Record 106 (A2 minimizes the capacity held ways use, epsilon a
 way; each held way uses epsilon of its context's capacity, B04).
status: SUPPLIED definitions, this seat's. The receiver is modelled as Seeker 195's class has it: labelled marks,
 each the calculus's cross over the nodes it reads, updated together, with a drive. Nothing is derived from the
 inputs here.
statement: in words.
 1. A drawing of n marks: each mark reads a finite set of nodes, the marks and the drive.
 2. The cross over what a mark reads is marked exactly when nothing it reads is marked (the calculus: contents side
    by side are marked when any is; the cross inverts).
 3. A mark tells a node apart when some two states that differ only at that node give the mark different next
    values. The distinctions a drawing holds are the pairs (mark, node) with the mark telling the node apart.
 4. The connections of a drawing are the pairs (mark, node) with the mark reading the node, once per receiving mark.
 5. The price of a drawing is epsilon for each distinction its marks hold (record 106). Cheapest and fewest
    connections in a class of drawings are defined as usual.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false

namespace APFSib.CheapestDrawing

/-- 1. The nodes of a drawing with `n` marks: the marks and the drive. -/
abbrev Node (n : ℕ) : Type := Fin n ⊕ Unit

/-- 1. A drawing: each mark reads a finite set of nodes. -/
abbrev Drawing (n : ℕ) : Type := Fin n → Finset (Node n)

/-- A state: a value at every node, `true` for marked. -/
abbrev State (n : ℕ) : Type := Node n → Bool

/-- 2. The cross over what is read: marked exactly when nothing read is marked. -/
def cross {n : ℕ} (S : Finset (Node n)) (s : State n) : Bool := decide (∀ i ∈ S, s i = false)

/-- 2. The next value of mark `g`: the cross over what it reads. -/
def next {n : ℕ} (W : Drawing n) (g : Fin n) (s : State n) : Bool := cross (W g) s

/-- 3. Mark `g` tells node `i` apart. -/
def TellsApart {n : ℕ} (W : Drawing n) (g : Fin n) (i : Node n) : Prop :=
  ∃ s : State n, next W g s ≠ next W g (Function.update s i (!s i))

open Classical in
/-- 3. The distinctions a drawing holds. -/
noncomputable def held {n : ℕ} (W : Drawing n) : Finset (Fin n × Node n) :=
  Finset.univ.filter (fun p => TellsApart W p.1 p.2)

/-- 4. The connections of a drawing, once per receiving mark. -/
def connections {n : ℕ} (W : Drawing n) : Finset (Fin n × Node n) :=
  Finset.univ.filter (fun p => p.2 ∈ W p.1)

/-- 5. The price of a drawing: epsilon for each distinction its marks hold. -/
noncomputable def price {n : ℕ} (ε : ℝ) (W : Drawing n) : ℝ := ε * ((held W).card : ℝ)

/-- 5. Cheapest in a class of drawings. -/
def Cheapest {n : ℕ} (ε : ℝ) (K : Set (Drawing n)) (W : Drawing n) : Prop :=
  W ∈ K ∧ ∀ W' ∈ K, price ε W ≤ price ε W'

/-- 5. Fewest connections in a class of drawings (record 215). -/
def Fewest {n : ℕ} (K : Set (Drawing n)) (W : Drawing n) : Prop :=
  W ∈ K ∧ ∀ W' ∈ K, (connections W).card ≤ (connections W').card

end APFSib.CheapestDrawing
