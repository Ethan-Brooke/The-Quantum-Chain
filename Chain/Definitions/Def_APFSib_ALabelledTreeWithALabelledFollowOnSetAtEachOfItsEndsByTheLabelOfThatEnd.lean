/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_ALabelledTreeWithALabelledFollowOnSetAtEachOfItsEndsByTheLabelOfThatEnd
title: A labelled tree with a labelled follow-on set at each of its ends, by the label of that end
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 13:09 Pacific: "proceed", to this seat's line on piece c of the plan for item 7,
 the stage's full effect from a corner. The builder's MSG_349, which names this step. This seat's labelled trees
 (APFSib.LabelTree: LTreeM, graftL).
status: DEFINITIONS.
statement: in words.
 1. (bindL) T is a labelled tree with m labels, and g gives, for each of those labels and each situation, a
    labelled tree with k labels. bindL T g is T with g of a leaf's label and end set at that leaf. It is a
    labelled tree with k labels.
note: graftL sets one follow-on at every end of a tree with no labels; bindL chooses the follow-on by the label.
 Setting a leaf of another label at each end renames the labels. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFSib_LabelledProcessTreesTheirBareTreeTheLabelOfEachLeafTheFullEffectOfALabelATreeWithALabelledTreeSetAtEachEndAndAReadWorldsLabelledTreeAsOneOfTheHeldWorld

set_option autoImplicit false

open APFSib.MTree APFSib.LabelTree

namespace APFSib.LabelBind

/-- 1. A labelled tree with a labelled follow-on set at each end, by that end's label. -/
def bindL {ι J : Type} {B : J → Type} {isem : ∀ s, B s → InstM ι J} {m k : ℕ} :
    {s : J} → LTreeM B isem m s → (Fin m → ∀ s', LTreeM B isem k s') → LTreeM B isem k s
  | _, .leaf s a, g => g a s
  | _, .step s b child, g => .step s b (fun j => bindL (child j) g)

end APFSib.LabelBind
