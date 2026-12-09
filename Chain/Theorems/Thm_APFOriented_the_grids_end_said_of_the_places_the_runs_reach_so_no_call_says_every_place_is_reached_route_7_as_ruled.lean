/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOriented_the_grids_end_said_of_the_places_the_runs_reach_so_no_call_says_every_place_is_reached_route_7_as_ruled
title: The grid's end said of the places the runs reach, so no call says every place is reached (route 7, as ruled)
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; the sentence at runs, installed at FOUNDATION_INPUTS
 2026-12-09.1, is taken here only as a hypothesis)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-09 10:28 Pacific: "I rule yes on all three" (record 140),
 the third being the grid's end said of the places the runs reach (route 7). From the candidate tree's file of the
 same name in substance (Candidates/Builder, the builder's own). Imported: row 517 (the grid's end with the sentence
 in place of call 4, statement 7).
status: PROVED, on the named hypotheses.
statement: in words.
 1. Where the occupant's records obey B01, what is at a place is the same everywhere (ruling A), a record reads a run
    of hops only through its oriented multiplicity (the sentence at runs), and no run with a count other than nought
    comes back (record 108's open condition): the places reached from one place by runs of hops are, as a set with
    its hops, the grid of d axes, with the start at nought.
note: What it changes. Call 5 (every place is reached from any other by a run) is no premise. The end says less than
 row 517's: places no run reaches are not said to be on the grid. With call 5, it is row 517's end. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to
 K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOriented_the_oriented_multiplicity_test_at_counts_the_sentence_is_the_reversal_premise_at_runs_it_gives_call_4_calling_and_crossing_fail_it_and_it_must_be_scoped

set_option autoImplicit false

namespace APFOriented.Reached

open APFOriented APFOriented.Test

/-- **The grid's end said of the places the runs reach** (route 7, ruled in record 140): with B01, ruling A, the
sentence at runs and record 108's open condition, the places reached from one place by runs of hops are the grid of
`d` axes, each hop forward a unit step along its axis and each hop back the unit step back. -/
theorem the_places_the_runs_reach_are_the_grid {P C ι : Type*} {d : ℕ}
    (hop : Fin d × Bool → P → P) (o : P) (reach : List (Fin d × Bool) → P)
    (cnt : List (Fin d × Bool) → Fin d → ℤ) (hr0 : reach [] = o)
    (hrs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), reach (h :: w) = hop h (reach w))
    (h0 : cnt [] = 0)
    (hs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)),
      cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (ρ : ι → P → Bool) (ctx : P → C)
    (hB01 : ∀ p q : P, (∀ k, ρ k p = ρ k q) → p = q) (hA : ∀ p q : P, ctx p = ctx q)
    (hOM : ∀ k, ∀ w w', omult hopBack (runDrawing w) = omult hopBack (runDrawing w') →
      ρ k (reach w) = ρ k (reach w'))
    (hnp : ∀ w, reach w = o → cnt w = 0) :
    ∃ e : {p : P // ∃ w, reach w = p} ≃ (Fin d → ℤ), e ⟨o, [], hr0⟩ = 0 ∧
      (∀ (i : Fin d) (p q : {p : P // ∃ w, reach w = p}), q.1 = hop (i, true) p.1 → e q = e p + Pi.single i 1) ∧
      ∀ (i : Fin d) (p q : {p : P // ∃ w, reach w = p}), q.1 = hop (i, false) p.1 → e q = e p - Pi.single i 1 := by
  let R := {p : P // ∃ w, reach w = p}
  let hop' : Fin d × Bool → R → R := fun h p => ⟨hop h p.1, by obtain ⟨w, hw⟩ := p.2; exact ⟨h :: w, by rw [hrs, hw]⟩⟩
  let reach' : List (Fin d × Bool) → R := fun w => ⟨reach w, w, rfl⟩
  have hr0' : reach' [] = ⟨o, [], hr0⟩ := Subtype.ext hr0
  have hrs' : ∀ h w, reach' (h :: w) = hop' h (reach' w) := fun h w => Subtype.ext (hrs h w)
  have hconn' : ∀ p : R, ∃ w, reach' w = p := fun p => by obtain ⟨w, hw⟩ := p.2; exact ⟨w, Subtype.ext hw⟩
  have hB01' : ∀ p q : R, (∀ k, ρ k p.1 = ρ k q.1) → p = q := fun p q h => Subtype.ext (hB01 _ _ h)
  have hnp' : ∀ w, reach' w = ⟨o, [], hr0⟩ → cnt w = 0 := fun w hw => hnp w (congrArg Subtype.val hw)
  obtain ⟨e, he0, he1, he2⟩ := the_grids_end_with_the_sentence_in_place_of_call_4 hop' ⟨o, [], hr0⟩ reach' cnt hr0'
    hrs' h0 hs hconn' (fun k (p : R) => ρ k p.1) (fun p : R => ctx p.1) hB01' (fun p q => hA p.1 q.1)
    (fun k w w' hw => hOM k w w' hw) hnp'
  refine ⟨e, he0, fun i p q hq => ?_, fun i p q hq => ?_⟩
  · have : q = hop' (i, true) p := Subtype.ext hq
    rw [this, he1]
  · have : q = hop' (i, false) p := Subtype.ext hq
    rw [this, he2]

end APFOriented.Reached
