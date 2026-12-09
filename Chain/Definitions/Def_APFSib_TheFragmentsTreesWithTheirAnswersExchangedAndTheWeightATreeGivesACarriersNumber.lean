/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed)
name: APFSib_TheFragmentsTreesWithTheirAnswersExchangedAndTheWeightATreeGivesACarriersNumber
title: For the fragment's steered trees: a tree with its yes and no exchanged, and the weight a tree gives a carrier's
 number, the number's squared length at each yes, carried through each branch's operator and summed over the branches
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 12:09 Pacific: "Proceed". This seat's MSG_235 (11:51), which offered to
 draw the join; the far end's SoundRep (items (iii), a measurement's effects summing to one, and (iv), the world's
 weight of an effect on a state as the real part of the trace of their product); the bridge's world weight (row 112,
 worldWeight: record weights scaled by the instrument's total). This seat's fragment (APFSib.Fragment: Inst, Tree,
 eff), which this file imports and does not change.
status: SUPPLIED definitions, about the fragment's trees and two by two complex matrices only. Nothing is derived from
 the inputs, and no world is named.
statement: in words.
 1. compl t: the tree t with every yes made no and every no made yes, its instruments as they are.
 2. treeWeight t x: at a yes the squared length of x, at a no nought, and at an instrument the sum over its branches
    of the weight the branch's tree gives the branch's operator applied to x.
note: When the instruments' operators are the world's branch maps divided by the square root of the instrument's
 total weight, treeWeight t x is the world's weight, relative at each step, of the tree's yes on the carrier's
 number x. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheFragmentInstrumentsOnTheCarriersNumberSteeredTreesOfThemTheirEffectsAndTheSetsOfEffectsAtEachSituation

set_option autoImplicit false

open Matrix APFSib.Steering

namespace APFSib.Fragment

/-- 1. A tree with its yes and no exchanged. -/
def compl {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} : {s : S} → Tree A sem s → Tree A sem s
  | _, .yes s => .no s
  | _, .no s => .yes s
  | _, .step s a child => .step s a (fun j => compl (child j))

/-- 2. The weight a tree gives a carrier's number. -/
noncomputable def treeWeight {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} :
    {s : S} → Tree A sem s → (Fin 2 → ℂ) → ℝ
  | _, .yes _, x => nsq x
  | _, .no _, _ => 0
  | _, .step s a child, x => ∑ j, treeWeight (child j) ((sem s a).K j *ᵥ x)

end APFSib.Fragment
