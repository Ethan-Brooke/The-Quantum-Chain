/-
APF Foundation Ledger — definition node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_WhatAMarkOfANetworkTellsApartAndThePriceOfANetworkAtEpsilonAHeldDistinction
title: What a mark of a network tells apart, and the price of a network at epsilon a held distinction
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 10:17: "yes, then lets derive e4 raw form". Records 106 and 215; Closet
 545c7a8 (fewest connections is cheapest, on drawings); the chain's networks of marks (row 1527's definition file,
 copied byte for byte).
status: SUPPLIED definitions, this seat's, on the chain's own `Net`. Nothing is derived from the inputs here.
statement: in words.
 1. A mark tells the input apart when some state gives it different crosses at the two inputs; it tells a mark k
    apart when some input and state give it different crosses before and after k is turned.
 2. What a mark holds: the things it tells apart. The price of a network: epsilon for each thing each mark holds
    (record 106).
 3. The connections of a network: how many things each mark reads, summed over the marks (record 215's count).
 4. Cheapest and fewest connections in a class of networks.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_NetworksOfMarksWhatTheChainAsksOfARingAndTheCountsTwoKnocksOn
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

namespace APFSib.CheapestNet

open APFSib.EightMarks

/-- 1. Mark `i` tells the thing `s` apart. -/
def TellsApart {n : ℕ} (w : Net n) (i : Fin n) : Option (Fin n) → Prop
  | none => ∃ z : Fin n → Bool, cross w false z i ≠ cross w true z i
  | some k => ∃ (a : Bool) (z : Fin n → Bool), cross w a z i ≠ cross w a (Function.update z k (!z k)) i

open Classical in
/-- 2. What mark `i` holds: the things it tells apart. -/
noncomputable def holds {n : ℕ} (w : Net n) (i : Fin n) : Finset (Option (Fin n)) :=
  Finset.univ.filter (fun s => TellsApart w i s)

/-- 2. The price of a network: epsilon for each thing each mark holds. -/
noncomputable def price {n : ℕ} (ε : ℝ) (w : Net n) : ℝ := ε * ((∑ i, (holds w i).card : ℕ) : ℝ)

/-- 3. The connections of a network. -/
def connections {n : ℕ} (w : Net n) : ℕ := ∑ i, (w i).card

/-- 4. Cheapest in a class of networks. -/
def Cheapest {n : ℕ} (ε : ℝ) (K : Set (Net n)) (w : Net n) : Prop :=
  w ∈ K ∧ ∀ w' ∈ K, price ε w ≤ price ε w'

/-- 4. Fewest connections in a class of networks. -/
def Fewest {n : ℕ} (K : Set (Net n)) (w : Net n) : Prop :=
  w ∈ K ∧ ∀ w' ∈ K, connections w ≤ connections w'

end APFSib.CheapestNet
