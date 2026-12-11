/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_ATryWhosePrepTellsTheFlatResourcesPhasesOnEachOfItsBranchesAndItsRetries
title: A try whose prep tells the flat resource's phases on each of its branches, and its retries
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 13:39 Pacific: "proceed". This seat's NOTE of 13:27: for the one world only prep and
 the readings are left. This seat's computation of the one world's x-reading branches (NOTE of 13:58): each
 leaves the number at one of its two corners, so the flat resource can be made exactly, with phases known on each
 branch but not one for all.
status: DEFINITIONS. Names only.
statement:
 1. tryThenH: prep, given as a tree builder that takes what to do at each of its ends, told the phases of the flat
    resource it made there (or nothing, where it made none); where it made one and both meetings are to be had, the
    rest of a try with corrections for those phases; otherwise a given tree.
 2. retryTreeH: up to N such tries, each where the last made no resource; with N = 0, nothing.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheMeetingRuleOfOnePlaceAndOneContextTriesOfTheCZResourceTreeRetriedWhereTheHelpersDoNotComeHomeAndThePartsAndWeightsAlongOneAndCZ

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.ResRetry

namespace APFSib.PhaseTry

variable {S : Type} {A : S → Type}

/-- 1. One try whose prep tells, at each end, the phases of the flat resource it made there. -/
noncomputable def tryThenH (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (prepC : (Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s) →
      ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (corrH : (Fin 2 → ℂ) → (Fin 2 → ℂ) → Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s,
      TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (cont : ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s) (s0 : Fin 4 → S) :
    TreeM (JAct4 A meets) (jsem4 sem meets) s0 :=
  prepC (fun o s1 => Option.elim o (cont s1) (fun h =>
    if hc : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true then
      succTree sem meets rd rdSide axis (corrH h.1 h.2) s1 hc
    else cont s1)) s0

/-- 2. Up to N such tries. -/
noncomputable def retryTreeH (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (prepC : (Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s) →
      ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (corrH : (Fin 2 → ℂ) → (Fin 2 → ℂ) → Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s,
      TreeM (JAct4 A meets) (jsem4 sem meets) s) :
    ℕ → ∀ s0, TreeM (JAct4 A meets) (jsem4 sem meets) s0
  | 0, s0 => .done s0
  | N + 1, s0 => tryThenH sem meets prepC rd rdSide axis corrH (retryTreeH sem meets prepC rd rdSide axis corrH N) s0

end APFSib.PhaseTry
