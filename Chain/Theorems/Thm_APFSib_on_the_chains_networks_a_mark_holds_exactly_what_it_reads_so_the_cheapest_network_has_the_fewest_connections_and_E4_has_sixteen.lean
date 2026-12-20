/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_on_the_chains_networks_a_mark_holds_exactly_what_it_reads_so_the_cheapest_network_has_the_fewest_connections_and_E4_has_sixteen
title: On the chain's networks, a mark holds exactly what it reads; so the cheapest network has the fewest
 connections, and E4 has sixteen
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 10:17. Records 106 and 215. Closet 545c7a8 proved the same on drawings of
 crosses; this file proves it on the chain's own `Net` (row 1527's definitions, copied byte for byte), so that the
 finite search of this packet and the chain's E4 theorems speak of one price.
status: theorems on supplied definitions only. Research under record 196; no count change.
statement: in words.
 1. A mark holds exactly the things it reads: it tells apart the input exactly when it reads the input, and a mark
    exactly when it reads that mark.
 2. So a network costs epsilon times its connections.
 3. With epsilon positive, in any class of networks the cheapest are exactly those with the fewest connections.
 4. E4 has sixteen connections.
note: What it does not show: the search. That the networks of eight marks meeting A, B, Q, C and S with at most
 sixteen connections are exactly E4 renamed is a finite check by SAT in this packet's search/ folder, not typed.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_WhatAMarkOfANetworkTellsApartAndThePriceOfANetworkAtEpsilonAHeldDistinction

set_option autoImplicit false

namespace APFSib.CheapestNet

open APFSib.EightMarks

variable {n : ℕ}

/-- The cross is marked exactly when nothing read is marked. -/
theorem cross_eq_true_iff (w : Net n) (a : Bool) (z : Fin n → Bool) (i : Fin n) :
    cross w a z i = true ↔ ∀ s ∈ w i, valueOf a z s = false := by
  simp [cross]

/-- Two crosses agree when the values of what is read agree. -/
theorem cross_congr (w : Net n) (i : Fin n) (a a' : Bool) (z z' : Fin n → Bool)
    (h : ∀ s ∈ w i, valueOf a z s = valueOf a' z' s) : cross w a z i = cross w a' z' i := by
  rw [Bool.eq_iff_iff, cross_eq_true_iff, cross_eq_true_iff]
  constructor
  · intro H s hs
    rw [← h s hs]
    exact H s hs
  · intro H s hs
    rw [h s hs]
    exact H s hs

/-- 1. A mark tells apart what it reads. -/
theorem tells_apart_what_it_reads (w : Net n) (i : Fin n) (s : Option (Fin n)) (hs : s ∈ w i) :
    TellsApart w i s := by
  have h0 : cross w false (fun _ => false) i = true := by
    rw [cross_eq_true_iff]
    intro t _
    cases t <;> rfl
  cases s with
  | none =>
    refine ⟨fun _ => false, fun heq => ?_⟩
    have h1 : cross w true (fun _ => false) i ≠ true := by
      rw [Ne, cross_eq_true_iff]
      intro H
      exact absurd (H none hs) (by simp [valueOf])
    exact h1 (heq.symm.trans h0)
  | some k =>
    refine ⟨false, fun _ => false, fun heq => ?_⟩
    have h1 : cross w false (Function.update (fun _ => false) k (!((fun _ : Fin n => false) k))) i ≠ true := by
      rw [Ne, cross_eq_true_iff]
      intro H
      have := H (some k) hs
      simp [valueOf] at this
    exact h1 (heq.symm.trans h0)

/-- 1. A mark tells apart nothing it does not read. -/
theorem tells_apart_only_what_it_reads (w : Net n) (i : Fin n) (s : Option (Fin n)) (hs : s ∉ w i) :
    ¬ TellsApart w i s := by
  cases s with
  | none =>
    rintro ⟨z, hz⟩
    apply hz
    apply cross_congr
    intro t ht
    cases t with
    | none => exact absurd ht hs
    | some k => rfl
  | some k =>
    rintro ⟨a, z, hz⟩
    apply hz
    apply cross_congr
    intro t ht
    cases t with
    | none => rfl
    | some j =>
      have hne : j ≠ k := fun e => hs (e ▸ ht)
      simp [valueOf, hne]

/-- 1. What a mark holds is what it reads. -/
theorem holds_eq (w : Net n) (i : Fin n) : holds w i = w i := by
  ext s
  simp only [holds, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ht
    by_contra hn
    exact tells_apart_only_what_it_reads w i s hn ht
  · exact tells_apart_what_it_reads w i s

/-- 2. A network costs epsilon times its connections. -/
theorem price_eq (ε : ℝ) (w : Net n) : price ε w = ε * (connections w : ℝ) := by
  simp only [price, connections, holds_eq]

/-- 3. With epsilon positive, the cheapest networks of a class are exactly those with the fewest connections. -/
theorem the_cheapest_networks_are_those_with_the_fewest_connections (ε : ℝ) (hε : 0 < ε)
    (K : Set (Net n)) (w : Net n) : Cheapest ε K w ↔ Fewest K w := by
  have key : ∀ w' : Net n, price ε w ≤ price ε w' ↔ connections w ≤ connections w' := by
    intro w'
    rw [price_eq, price_eq]
    constructor
    · intro hle
      exact_mod_cast le_of_mul_le_mul_left hle hε
    · intro hle
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) hε.le
  constructor
  · rintro ⟨hw, hmin⟩
    exact ⟨hw, fun w' hw' => (key w').mp (hmin w' hw')⟩
  · rintro ⟨hw, hmin⟩
    exact ⟨hw, fun w' hw' => (key w').mpr (hmin w' hw')⟩

/-- 4. E4 has sixteen connections. -/
theorem e4_has_sixteen_connections : connections e4Net = 16 := by
  decide

end APFSib.CheapestNet
