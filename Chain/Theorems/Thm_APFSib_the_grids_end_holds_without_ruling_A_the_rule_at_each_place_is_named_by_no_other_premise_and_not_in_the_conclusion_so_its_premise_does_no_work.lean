/-
APF Foundation Ledger — theorem node (Sib, atom pass 7, 2026-12-11; not gated, not reviewed)
name: APFSib_the_grids_end_holds_without_ruling_A_the_rule_at_each_place_is_named_by_no_other_premise_and_not_in_the_conclusion_so_its_premise_does_no_work
title: The grid's end holds without ruling A: the rule at each place is named by no other premise and is not in the
 conclusion, so its premise does no work
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 16:08: "yes, lets collapse what we can here - proceed as advised", on Sib's
 advice of 15:50 to restate the grid's end without ruling A. BASIS 50: the basement's ruling A ("where nothing is
 held, the rule is the same at every place") is reached at one site, the grid's end's hA : ∀ p q, ctx p = ctx q
 (APFOriented.Reached.the_places_the_runs_reach_are_the_grid, route 7, record 140). The rule ctx : P → C appears in
 no other premise and not in the conclusion. BASIS 44 section 3: an item can leave by the ends restated so that they
 do not use it. Imported: that end only.
status: PROVED (standard axioms).
statement: in words.
 1. (The grid's end without ruling A.) With B01 (hB01), the sentence at runs (hOM) and record 108's open condition
    (hnp), the places reached from one place by runs of hops are the grid of d axes, with the start at nought, each
    hop forward a unit step along its axis and each hop back the unit step back. No rule at a place, and no ruling A.
 2. (Nothing is lost.) The grid's end as stated with ruling A, for any rule ctx and any hA, follows from 1.
note: What it shows, and what it does not. As typed, ruling A's premise does no work at the grid's end: the end
 holds for every hop map, record map and reach map without it (1), and the end with it is a consequence (2). It
 does not show that ruling A has no content. "The rule is the same at every place" may be carried, in this typing,
 by the end's single hop map hop : Fin d × Bool → P → P, one map for every place, which the count attributes to no
 item. If the Auditor or the author reads it so, ruling A's site moves from hA to hop and ruling A stays. If not,
 with 1 in the place of the grid's end, ruling A is reached by no end. The premises the end keeps: hB01 (B01 and
 call 7), hOM (the basement's oriented multiplicity, at runs), hnp (record 108, open), and the definitions of reach
 and the count (hr0, hrs, h0, hs). No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOriented_the_grids_end_said_of_the_places_the_runs_reach_so_no_call_says_every_place_is_reached_route_7_as_ruled

set_option autoImplicit false

namespace APFSib.GridWithoutRulingA

open APFOriented APFOriented.Test

/-- **1. The grid's end without ruling A:** with B01, the sentence at runs and record 108's open condition, the
places the runs reach from one place are the grid of `d` axes. No rule at a place is named. -/
theorem the_places_the_runs_reach_are_the_grid_without_ruling_A {P ι : Type*} {d : ℕ}
    (hop : Fin d × Bool → P → P) (o : P) (reach : List (Fin d × Bool) → P)
    (cnt : List (Fin d × Bool) → Fin d → ℤ) (hr0 : reach [] = o)
    (hrs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), reach (h :: w) = hop h (reach w))
    (h0 : cnt [] = 0)
    (hs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)),
      cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (ρ : ι → P → Bool)
    (hB01 : ∀ p q : P, (∀ k, ρ k p = ρ k q) → p = q)
    (hOM : ∀ k, ∀ w w', omult hopBack (runDrawing w) = omult hopBack (runDrawing w') →
      ρ k (reach w) = ρ k (reach w'))
    (hnp : ∀ w, reach w = o → cnt w = 0) :
    ∃ e : {p : P // ∃ w, reach w = p} ≃ (Fin d → ℤ), e ⟨o, [], hr0⟩ = 0 ∧
      (∀ (i : Fin d) (p q : {p : P // ∃ w, reach w = p}), q.1 = hop (i, true) p.1 → e q = e p + Pi.single i 1) ∧
      ∀ (i : Fin d) (p q : {p : P // ∃ w, reach w = p}), q.1 = hop (i, false) p.1 → e q = e p - Pi.single i 1 :=
  APFOriented.Reached.the_places_the_runs_reach_are_the_grid (C := Unit) hop o reach cnt hr0 hrs h0 hs ρ
    (fun _ => ()) hB01 (fun _ _ => rfl) hOM hnp

/-- **2. Nothing is lost:** the grid's end as stated with ruling A, for any rule `ctx` and any `hA`, follows from 1;
`ctx` and `hA` are not used. -/
theorem the_grids_end_with_ruling_A_follows {P C ι : Type*} {d : ℕ}
    (hop : Fin d × Bool → P → P) (o : P) (reach : List (Fin d × Bool) → P)
    (cnt : List (Fin d × Bool) → Fin d → ℤ) (hr0 : reach [] = o)
    (hrs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), reach (h :: w) = hop h (reach w))
    (h0 : cnt [] = 0)
    (hs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)),
      cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (ρ : ι → P → Bool) (_ctx : P → C)
    (hB01 : ∀ p q : P, (∀ k, ρ k p = ρ k q) → p = q) (_hA : ∀ p q : P, _ctx p = _ctx q)
    (hOM : ∀ k, ∀ w w', omult hopBack (runDrawing w) = omult hopBack (runDrawing w') →
      ρ k (reach w) = ρ k (reach w'))
    (hnp : ∀ w, reach w = o → cnt w = 0) :
    ∃ e : {p : P // ∃ w, reach w = p} ≃ (Fin d → ℤ), e ⟨o, [], hr0⟩ = 0 ∧
      (∀ (i : Fin d) (p q : {p : P // ∃ w, reach w = p}), q.1 = hop (i, true) p.1 → e q = e p + Pi.single i 1) ∧
      ∀ (i : Fin d) (p q : {p : P // ∃ w, reach w = p}), q.1 = hop (i, false) p.1 → e q = e p - Pi.single i 1 :=
  the_places_the_runs_reach_are_the_grid_without_ruling_A hop o reach cnt hr0 hrs h0 hs ρ hB01 hOM hnp

end APFSib.GridWithoutRulingA
