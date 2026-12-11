/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_LabelledProcessTreesTheirBareTreeTheLabelOfEachLeafTheFullEffectOfALabelATreeWithALabelledTreeSetAtEachEndAndAReadWorldsLabelledTreeAsOneOfTheHeldWorld
title: Labelled process trees on the corners of any finite set of numbers: their bare tree, the label of each leaf,
 the full effect of a label, a tree with a labelled tree set at each of its ends, and a labelled tree of the read
 world as one of the held world
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 20:08 Pacific: "Proceed", to this seat's offer to start the effect clause on rank
 four. This seat's plan of 11:09, item 3. Row 185's process trees (APFSib.MTree); row 191's joint fragment, whose
 effects are trees with a set of leaves read yes and whose measurements are trees with each leaf labelled; row 209's
 world whose meetings are held or read.
status: DEFINITIONS.
statement:
 1. LTreeM: a process tree of instruments each of whose leaves carries one of k labels.
 2. bare, labelOf: the tree with its labels forgotten, and the label of each of that tree's leaves, in the order
    leafKM counts them.
 3. fullEff: the full effect of a label, on all the corners: one at a leaf with that label, nought at any other
    leaf, and at a step the sum over its branches of the branch map's adjoint, the child's full effect, the branch
    map.
 4. graftL: a tree with a labelled tree from each situation set at each of its ends.
 5. heldL: a labelled tree of the world of two carriers and two helpers as a labelled tree of the world whose
    meetings are held or read, act for act.
note: These give the joint fragment's effects and measurements a form that composes: labels are set as the tree is
 built, not afterwards on its leaves by number. No lane. No claim that the transfer is forced, that the carrier gap
 is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheJointFragmentOfTheWorldWhoseMeetingsAreHeldOrReadTreesOnTheJointWithLeavesReadYesOrLabelledAndTheWorldsWeight

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.HoldWorld

namespace APFSib.LabelTree

/-- 1. A process tree of instruments each of whose leaves carries one of `k` labels. -/
inductive LTreeM {ι J : Type} (B : J → Type) (isem : ∀ s, B s → InstM ι J) (k : ℕ) : J → Type where
  | leaf (s : J) (o : Fin k) : LTreeM B isem k s
  | step (s : J) (b : B s) (child : (j : Fin (isem s b).n) → LTreeM B isem k ((isem s b).next j)) :
      LTreeM B isem k s

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {B : J → Type} {isem : ∀ s, B s → InstM ι J} {k : ℕ}

/-- 2. The tree with its labels forgotten. -/
def bare : {s : J} → LTreeM B isem k s → TreeM B isem s
  | _, .leaf s _ => .done s
  | _, .step s b child => .step s b (fun j => bare (child j))

/-- 2. The label of each leaf of the bare tree, in the order `leafKM` counts them. -/
def labelOf : {s : J} → (t : LTreeM B isem k s) → Fin (leafNM (bare t)) → Fin k
  | _, .leaf _ o => fun _ => o
  | _, .step _ _ child => fun l =>
      labelOf (child ((finSigmaFinEquiv (n := fun j => leafNM (bare (child j)))).symm l).1)
        ((finSigmaFinEquiv (n := fun j => leafNM (bare (child j)))).symm l).2

/-- 3. The full effect of the label `o`: one at a leaf labelled `o`, nought at any other leaf; at a step, the sum
over its branches of the branch map's adjoint, the child's full effect, and the branch map. -/
noncomputable def fullEff : {s : J} → LTreeM B isem k s → Fin k → Matrix ι ι ℂ
  | _, .leaf _ o', o => if o' = o then 1 else 0
  | _, .step s b child, o => ∑ j, ((isem s b).K j)ᴴ * fullEff (child j) o * (isem s b).K j

/-- 4. A tree with a labelled tree from each situation set at each of its ends. -/
def graftL : {s : J} → TreeM B isem s → (∀ s', LTreeM B isem k s') → LTreeM B isem k s
  | _, .done s, f => f s
  | _, .step s b child, f => .step s b (fun j => graftL (child j) f)

/-- 5. A labelled tree of the world of two carriers and two helpers as a labelled tree of the world whose meetings
are held or read, act for act. -/
noncomputable def heldL {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {k : ℕ} :
    {s : Fin 4 → S} → LTreeM (JAct4 A meets) (jsem4 sem meets) k s →
      LTreeM (JAct4H A meets) (jsem4H sem meets) k s
  | _, .leaf s o => .leaf s o
  | _, .step s b child => .step s (.inl b) (fun j => heldL (child j))

end APFSib.LabelTree
