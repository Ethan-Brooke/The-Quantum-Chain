/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 305, 2026-11-30; not gated, not reviewed)
name: APFOne_AProcessTreesLeavesTheirOperatorsAndItsActOnAMixtureNumberByNumberAndTheProcessesOfTheFragmentOfLabelledTrees
title: A process tree's leaves, the operator along each, and its act on a mixture number by number; the processes of the
 fragment of labelled trees at a situation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 06:42 Pacific: "Yes", to this seat's question of 2026-11-29 22:06,
 whether a process includes a steered tree of the instruments with the partner's records read for the steering and
 then forgotten (RULING of 06:45). The ruling of 2026-11-28 15:49, "Mixtures of raw states only". This seat's pass 295
 (PTree, its channel act, ad) and the bridge's Mix, vec, weight and e1 (pass 282). Sib's ltreeFragment (row 158).
status: DEFINITIONS.
statement: in words.
 1. (leafN) A tree's leaves: one for a tree that is done, and the sum over the branches of the branch trees' leaves.
 2. (leafK) The operator along a leaf: the branch maps met along it, taken in turn, the first rightmost.
 3. (leafShare) The share of a number's weight a leaf leaves, read as a rational at least nought where it is one, and
    nought otherwise.
 4. (leafNum) A raw number of weight other than nought along whose vector what the leaf leaves lies, where there is
    one, and e1 otherwise.
 5, 6. (mixQ, mixU) For each number of a mixture and each leaf: its weight in the mixture times the leaf's share, and
    the number it is sent to.
 7. (mixAct) A process tree acting on a mixture, number by number: each number goes along each leaf to what the branch
    maps leave of it there, weighed as in 5. The weights are divided by their total; where the total is nought, the
    mixture is left as it is.
 8. (treeProcs) The processes at s0 of the fragment of labelled trees: the process trees at s0, so acting.
note: The divided total is one for the world's instruments (pass 305's Thm). The choice in 3 and 4 picks a rational and
 a raw number where they exist. Any choice gives the same matrix, since a number's matrix over its weight does not
 change when the number is scaled. That 3 and 4 exist for the world's trees is proved, not assumed. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to
 K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheFragmentsLabelledTreesEachLeafAnOutcomeOutOfKTheYesNoTreeOfAnOutcomeAndTheFragmentWhoseMeasurementsTheyAre
import Definitions.Def_APFProc_AProcessTreeOfAvailableInstrumentsItsChannelAndTheChannelsRealizedAtASituation

set_option autoImplicit false
open Matrix APFSib.Steering APFSib.Fragment APFProc.Channels APFProc.Trees APFBridge APFPaper6.TurnRule3

namespace APFOne.TreeMix

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S}

/-- 1. The number of a process tree's leaves. -/
def leafN : {s : S} → PTree A sem s → ℕ
  | _, .done _ => 1
  | _, .step _ _ child => ∑ j, leafN (child j)

/-- 2. The operator along each leaf: the branch maps met along it, taken in turn, the first rightmost. -/
def leafK : {s : S} → (t : PTree A sem s) → Fin (leafN t) → M2
  | _, .done _ => fun _ => 1
  | _, .step s a child => fun l =>
      leafK (child ((finSigmaFinEquiv (n := fun j => leafN (child j))).symm l).1)
        ((finSigmaFinEquiv (n := fun j => leafN (child j))).symm l).2 *
      (sem s a).K ((finSigmaFinEquiv (n := fun j => leafN (child j))).symm l).1

open Classical in
/-- 3. The share of a number's weight a leaf leaves, read as a rational at least nought where it is one, and
nought otherwise. Here `x` is what the leaf leaves of the number's vector. -/
noncomputable def leafShare (x : Fin 2 → ℂ) (v : Num4) : ℚ :=
  if h : ∃ r : ℚ, 0 ≤ r ∧ (r : ℝ) * (weight v : ℝ) = nsq x then Classical.choose h else 0

open Classical in
/-- 4. A raw number of weight other than nought along whose vector `x` lies, where there is one, and e1 otherwise. -/
noncomputable def leafNum (x : Fin 2 → ℂ) : Num4 :=
  if h : ∃ u : Num4, weight u ≠ 0 ∧ ∃ c : ℂ, x = c • vec u then Classical.choose h else e1

/-- 5. The weight each number of a mixture and each leaf of a tree are given, before the total is taken out. -/
noncomputable def mixQ {s : S} (t : PTree A sem s) (σ : Mix) (k : Fin (σ.1 * leafN t)) : ℚ :=
  (σ.2.1 (finProdFinEquiv.symm k).1).1 *
    leafShare ((leafK t (finProdFinEquiv.symm k).2).mulVec (vec (σ.2.1 (finProdFinEquiv.symm k).1).2))
      (σ.2.1 (finProdFinEquiv.symm k).1).2

/-- 6. The number each number of a mixture is sent to along each leaf. -/
noncomputable def mixU {s : S} (t : PTree A sem s) (σ : Mix) (k : Fin (σ.1 * leafN t)) : Num4 :=
  leafNum ((leafK t (finProdFinEquiv.symm k).2).mulVec (vec (σ.2.1 (finProdFinEquiv.symm k).1).2))

/-- 7. A process tree acting on a mixture, number by number: each number goes along each leaf to what the branch
maps leave of it there, weighed by its weight in the mixture times the leaf's share of its weight. The weights
are divided by their total, and where the total is nought the mixture is left as it is. -/
noncomputable def mixAct {s : S} (t : PTree A sem s) (σ : Mix) : Mix :=
  if hT : 0 < ∑ k, mixQ t σ k then
    ⟨σ.1 * leafN t, fun k => (mixQ t σ k / ∑ k, mixQ t σ k, mixU t σ k),
      ⟨fun k => ⟨div_nonneg (mul_nonneg (σ.2.2.1 _).1 (by
          unfold leafShare
          split_ifs with h
          · exact (Classical.choose_spec h).1
          · exact le_refl 0)) hT.le, by
          dsimp only
          unfold mixU leafNum
          split_ifs with h
          · exact (Classical.choose_spec h).1
          · decide⟩,
        by
          dsimp only
          simp only [div_eq_mul_inv, ← Finset.sum_mul]
          exact mul_inv_cancel₀ hT.ne'⟩⟩
  else σ

/-- 8. The processes at `s0` of the fragment of labelled trees: the process trees at `s0`, each acting on a
mixture number by number. -/
noncomputable def treeProcs (s0 : S) : APFTarget.Processes (APFSib.Measure.ltreeFragment A sem s0) where
  Pr := PTree A sem s0
  act := fun t σ => mixAct t σ

end APFOne.TreeMix
