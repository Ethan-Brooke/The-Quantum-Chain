/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed)
name: APFSib_TwoWaysAtAPlaceAsPaper5sJointFragmentMixturesOfJointsHeldThereAndPairsOfWordsReadAtEveryPairOfPlacesAndSides
title: The joint beside the bridge. Two ways through any links, both at a place p, made into Paper 5's fragment in the bridge's manner: its states are finite mixtures with rational weights of joints held with both ways at p; its measurements are pairs of the bridge's measurements, one for each way; and with the bridge at p for each way it makes a composite in the far end's terms
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 15:54 Pacific: "Proceed" (Amendment F, item 2 of Sib's half:
 composites, item (v) and KTensor, for two ways through the joint). The author, 15:49: "Mixtures of raw states
 only". The builder's row 112 (the bridge: Meas, Out, Eff, Mix, row, ticks, outer, ket, vec, bridge). The builder's
 pass 249 joint under the tube form (runFirst, runSecond and the joint weight read at a corner). This seat's joint at
 a place (toC, ix) and its tick through links. The builder's row 104 (Fragment, Composite).
status: SUPPLIED definitions on the far end's bridge. Nothing is derived from the inputs. The mixing of joints and
 the coarse graining of pairs of outcomes are choices of the bridge, as for one way; they are not words or states of
 the world.
statement: in words.
 1. corners: the four corners of the joint in one row, the first way's side then the second way's.
 2. jweight J: a joint's weight, the weights of its two numbers added.
 3. jvec J: a joint as four complex numbers, its corners in row.
 4. JMix: finite mixtures, with rational weights summing to one, of joints of weight not nought.
 5. JMeas, JOut p m and JEff p: a pair of the bridge's measurements, one for each way; an outcome of each; and a
    pair of measurements with a finite set of pairs of outcomes.
 6. jreading L m p o J: the world's weight at a corner. The first way's list is run, then the second's, from J held
    with both ways at p alone; it is read at the two places of o, at the corner of o's two sides.
 7. jticks m: the ticks of the two lists, added.
 8. jointWeight L p s x: each joint's weights over the effect's pairs of outcomes, summed, scaled down by two for
    each tick and by the joint's own weight, and mixed.
 9. joint L p: the fragment.
 10. jrow L m p o: the row the pair of lists reads at the pair of outcomes, corner by corner the product of the two
     ways' rows.
 11. outerN, ketN, rhoJ and effJ: a row times its adjoint, a vector times its adjoint, and the matrices the joint
     gives a mixture and an effect.
 12. pairEf and pairSt: an effect of each way made an effect of the joint, the product of their sets of outcomes;
     and a mixture of each way made a mixture of the joint, of the pairs of their numbers with the products of their
     weights.
 13. jointComposite L p: the bridge at p for each way, with the joint, as a composite.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. Nothing here says a weight is a
 probability.
-/
import Definitions.Def_APFBridge_OneWayAtAPlaceAsPaper5sFragmentMixturesOfNumbersHeldThereAndWordsReadAtEveryPlaceAndSide
import Definitions.Def_APFOne_TheJointUnderTheTubeFormTheMatricesOfEachClassTheWordsOfBothWaysAtAnyPlaceAndTheWeightsTheyLeave

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFSib.JointBridge

open APFBridge

/-- 1. The four corners of the joint in one row: the first way's side, then the second way's. -/
def corners : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

/-- 2. A joint's weight: the weights of its two numbers, added. -/
def jweight (J : APFPaper6.TwoWays.Joint2) : ℤ := weight J.1 + weight J.2

/-- 3. A joint as four complex numbers, its corners in row. -/
noncomputable def jvec (J : APFPaper6.TwoWays.Joint2) : Fin 4 → ℂ := fun k => APFSib.Place.toC J (corners.symm k)

/-- 4. Finite mixtures, with rational weights summing to one, of joints of weight not nought. -/
abbrev JMix : Type :=
  Σ k : ℕ, {c : Fin k → ℚ × APFPaper6.TwoWays.Joint2 //
    (∀ i, 0 ≤ (c i).1 ∧ jweight (c i).2 ≠ 0) ∧ ∑ i, (c i).1 = 1}

/-- 5. The joint's measurements: one of the bridge's measurements for each way. -/
abbrev JMeas : Type := Meas × Meas

/-- 5. An outcome of each way's measurement. -/
abbrev JOut (p : V3) (m : JMeas) : Type := Out p m.1 × Out p m.2

/-- 5. The joint's effects: a pair of measurements and a finite set of pairs of their outcomes. -/
abbrev JEff (p : V3) : Type := Σ m : JMeas, Finset (JOut p m)

/-- 6. The world's weight at a corner: the first way's list run, then the second's, from `J` held with both ways
at `p` alone, read at the two places of `o`, at the corner of its two sides. -/
noncomputable def jreading (L : APFOne.Quarter.LinksQ) (m : JMeas) (p : V3) (o : JOut p m)
    (J : APFPaper6.TwoWays.Joint2) : ℝ :=
  Complex.normSq (APFSib.Place.toC (APFOne.TubeJoint.runSecond L m.2.1 (APFOne.TubeJoint.runFirst L m.1.1
    (APFPaper6.TwoWaysGrid.onlyAtJ p p J)) o.1.1.1 o.2.1.1) (APFSib.Place.ix o.1.2, APFSib.Place.ix o.2.2))

/-- 7. The ticks of the two lists, added. -/
def jticks (m : JMeas) : ℕ := ticks m.1.1 + ticks m.2.1

/-- 8. The world's weight of an effect of the joint on a mixture. -/
noncomputable def jointWeight (L : APFOne.Quarter.LinksQ) (p : V3) (s : JMix) (x : JEff p) : ℝ :=
  ∑ i, ((s.2.1 i).1 : ℝ) * ((∑ o ∈ x.2, jreading L x.1 p o (s.2.1 i).2) /
    ((2 : ℝ) ^ jticks x.1 * (jweight (s.2.1 i).2 : ℝ)))

/-- 9. The joint's fragment at `p`. -/
noncomputable def joint (L : APFOne.Quarter.LinksQ) (p : V3) : APFTarget.Fragment where
  St := JMix
  Ef := JEff p
  Ms := JMeas
  Out := JOut p
  outFin := fun _ => inferInstance
  effectOf := fun m o => ⟨m, {o}⟩
  weight := jointWeight L p

/-- 10. The row a pair of lists reads at a pair of outcomes: corner by corner, the two ways' rows multiplied. -/
noncomputable def jrow (L : APFOne.Quarter.LinksQ) (m : JMeas) (p : V3) (o : JOut p m) : Fin 4 → ℂ := fun k =>
  row L m.1.1 p o.1.1.1 o.1.2 (corners.symm k).1 * row L m.2.1 p o.2.1.1 o.2.2 (corners.symm k).2

/-- 11. A row of four times its adjoint. -/
noncomputable def outerN (a : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ := fun k l => star (a k) * a l

/-- 11. A vector of four times its adjoint. -/
noncomputable def ketN (u : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ := fun k l => u k * star (u l)

/-- 11. The density matrix the joint gives a mixture. -/
noncomputable def rhoJ (s : JMix) : Matrix (Fin 4) (Fin 4) ℂ := fun k l =>
  ∑ i, ((((s.2.1 i).1 : ℝ) / (jweight (s.2.1 i).2 : ℝ) : ℝ) : ℂ) * ketN (jvec (s.2.1 i).2) k l

/-- 11. The matrix the joint gives an effect. -/
noncomputable def effJ (L : APFOne.Quarter.LinksQ) (p : V3) (x : JEff p) : Matrix (Fin 4) (Fin 4) ℂ := fun k l =>
  (((1 : ℝ) / (2 : ℝ) ^ jticks x.1 : ℝ) : ℂ) * ∑ o ∈ x.2, outerN (jrow L x.1 p o) k l

/-- 12. An effect of each way made an effect of the joint: the product of their sets of outcomes. -/
def pairEf (p : V3) (a b : Eff p) : JEff p := ⟨(a.1, b.1), a.2 ×ˢ b.2⟩

/-- 12. A mixture of each way made a mixture of the joint: the pairs of their numbers, with the products of
their weights. -/
def pairSt (s t : Mix) : JMix :=
  ⟨s.1 * t.1, ⟨fun i => ((s.2.1 (finProdFinEquiv.symm i).1).1 * (t.2.1 (finProdFinEquiv.symm i).2).1,
      APFPaper6.TwoWays.pairOf (s.2.1 (finProdFinEquiv.symm i).1).2 (t.2.1 (finProdFinEquiv.symm i).2).2),
    ⟨fun i => ⟨mul_nonneg (s.2.2.1 _).1 (t.2.2.1 _).1, by
        have e : ∀ v w : Num4, jweight (APFPaper6.TwoWays.pairOf v w) = weight v * weight w := by
          intro v w
          simp only [jweight, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, weight]
          ring
        rw [e]
        exact mul_ne_zero (s.2.2.1 _).2 (t.2.2.1 _).2⟩, by
      rw [← (finProdFinEquiv (m := s.1) (n := t.1)).sum_comp]
      simp only [Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ← Finset.sum_mul, s.2.2.2, t.2.2.2, one_mul]⟩⟩⟩

/-- 13. The bridge at `p` for each way, with the joint, as a composite. -/
noncomputable def jointComposite (L : APFOne.Quarter.LinksQ) (p : V3) : APFTarget.Composite where
  A := bridge L p
  B := bridge L p
  AB := joint L p
  pairSt := pairSt
  pairEf := pairEf p

end APFSib.JointBridge
