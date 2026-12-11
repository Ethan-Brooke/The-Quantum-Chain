/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed)
name: APFSib_TheFragmentInstrumentsOnTheCarriersNumberSteeredTreesOfThemTheirEffectsAndTheSetsOfEffectsAtEachSituation
title: The fragment's words. An instrument at a situation: finitely many branches, each a matrix on the carrier's number
 and the situation it ends at, the matrices' squares summing to one; steered trees of instruments, a tree being a stop
 with yes, a stop with no, or an instrument with a tree for each branch at the situation where that branch ends; a
 tree's effect; and the set of the effects of the trees at each situation.
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 10:32 Pacific: "Good proceed". This seat's NOTE of 10:34 (the fragment
 designed) and RULING RECORD of 09:50 (calls 67 to 73 as advised, with the builder's riders; the apparatus condition
 as call 68 reads it). The ruling of 2026-11-28 15:49 (chances as relative weights). This seat's definition file of
 the morning (APFSib.Steering: M2).
status: SUPPLIED definitions, about two by two complex matrices and abstract situations only. No world is named: which
 instruments the world's words give, at which situations, is a separate question.
statement: in words.
 1. Inst s: an instrument at situation s: a number of branches, for each a matrix K and a situation next, with the sum
    of K's conjugate times K equal to one.
 2. Tree A sem s: for a family A of available instruments at each situation, read by sem: a stop with yes, a stop with
    no, or an available instrument at s with a tree for each branch at that branch's next situation.
 3. eff t: one for yes, nought for no, and for an instrument the sum over its branches of K's conjugate times the
    branch tree's effect times K.
 4. Effects A sem s: the effects of the trees at s.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheSteeringLimitApproachableEffectsOfOneWayAtAPlaceAndTheLawsOfATurnAReadingAndAQuarterTurn

set_option autoImplicit false

open Matrix APFSib.Steering

namespace APFSib.Fragment

/-- 1. An instrument at a situation. -/
structure Inst (S : Type) : Type where
  n : ℕ
  K : Fin n → M2
  next : Fin n → S
  sum_one : ∑ j, (K j)ᴴ * K j = 1

/-- 2. Steered trees of available instruments. -/
inductive Tree {S : Type} (A : S → Type) (sem : ∀ s, A s → Inst S) : S → Type where
  | yes (s : S) : Tree A sem s
  | no (s : S) : Tree A sem s
  | step (s : S) (a : A s) (child : (j : Fin (sem s a).n) → Tree A sem ((sem s a).next j)) : Tree A sem s

/-- 3. A tree's effect. -/
noncomputable def eff {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} : {s : S} → Tree A sem s → M2
  | _, .yes _ => 1
  | _, .no _ => 0
  | _, .step s a child => ∑ j, ((sem s a).K j)ᴴ * eff (child j) * (sem s a).K j

/-- 4. The effects of the trees at a situation. -/
def Effects {S : Type} (A : S → Type) (sem : ∀ s, A s → Inst S) (s : S) : Set M2 :=
  {E | ∃ t : Tree A sem s, eff t = E}

end APFSib.Fragment
