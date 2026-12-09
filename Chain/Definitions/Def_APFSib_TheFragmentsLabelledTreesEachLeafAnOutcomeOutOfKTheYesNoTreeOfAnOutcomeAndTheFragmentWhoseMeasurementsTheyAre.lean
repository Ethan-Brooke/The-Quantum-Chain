/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed, not filed in the tree)
name: APFSib_TheFragmentsLabelledTreesEachLeafAnOutcomeOutOfKTheYesNoTreeOfAnOutcomeAndTheFragmentWhoseMeasurementsTheyAre
title: The fragment's labelled trees: steered trees of available instruments whose leaves each carry one of k
 outcomes; the yes/no tree of an outcome; and the fragment of steered trees at a situation whose measurements are the
 labelled trees, with any number of outcomes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 14:51 Pacific: "OK, let's proceed", and 15:02: "You're on the right
 track with your hint follow that thread. Keep pulling it." This seat's MSG_244 (14:35): the third conjunct of the
 closure reading asks for a measurement with k outcomes for every k, and treeFragment's Out is Bool. The builder's
 MSG_245 (14:52), point 1: an outcome's effect must be an Ef, a yes/no tree. The Fragment's trees (APFSib.Fragment)
 and the join's mixWeight (APFSib.Join).
status: SUPPLIED definitions. Nothing is derived from the inputs.
statement: in words.
 1. LTree A sem k s: a leaf at s carrying an outcome in Fin k, or a step at s by an available instrument a with a
    labelled tree at each branch's next situation.
 2. yesAt o t: the yes/no tree of the same steps whose leaves labelled o answer yes and the others no.
 3. ltreeFragment A sem s0: states the bridge's mixtures; effects the yes/no trees at s0; measurements the labelled
    trees at s0 with any number k of outcomes, an outcome o's effect being yesAt o; the weight mixWeight.
note: A measurement here is one tree, one procedure: its outcomes are its leaves' labels. The states, effects and
 weight are treeFragment's, so its effect and state parts carry over unchanged. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFSib_TheJoinTheFragmentOfSteeredTreesAtASituationWithTheBridgesMixturesAsStatesAndTheWeightTheTreesGiveThem

set_option autoImplicit false

open APFSib.Fragment

namespace APFSib.Measure

/-- 1. Steered trees of available instruments whose leaves each carry one of `k` outcomes. -/
inductive LTree {S : Type} (A : S → Type) (sem : ∀ s, A s → Inst S) (k : ℕ) : S → Type where
  | leaf (s : S) (o : Fin k) : LTree A sem k s
  | step (s : S) (a : A s) (child : (j : Fin (sem s a).n) → LTree A sem k ((sem s a).next j)) : LTree A sem k s

/-- 2. The yes/no tree of the same steps, answering yes at the leaves labelled `o`. -/
def yesAt {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {k : ℕ} (o : Fin k) :
    {s : S} → LTree A sem k s → Tree A sem s
  | _, .leaf s o' => if o' = o then .yes s else .no s
  | _, .step s a child => .step s a (fun j => yesAt o (child j))

/-- 3. The fragment of steered trees at a situation whose measurements are the labelled trees. -/
noncomputable def ltreeFragment {S : Type} (A : S → Type) (sem : ∀ s, A s → Inst S) (s0 : S) : APFTarget.Fragment where
  St := APFBridge.Mix
  Ef := Tree A sem s0
  Ms := Σ k : ℕ, LTree A sem k s0
  Out := fun m => Fin m.1
  outFin := fun _ => inferInstance
  effectOf := fun m o => yesAt o m.2
  weight := APFSib.Join.mixWeight

end APFSib.Measure
