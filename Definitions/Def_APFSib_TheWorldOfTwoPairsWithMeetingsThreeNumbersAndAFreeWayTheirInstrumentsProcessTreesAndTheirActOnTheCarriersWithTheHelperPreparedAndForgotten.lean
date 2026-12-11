/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_TheWorldOfTwoPairsWithMeetingsThreeNumbersAndAFreeWayTheirInstrumentsProcessTreesAndTheirActOnTheCarriersWithTheHelperPreparedAndForgotten
title: The world of two pairs with meetings: three numbers and a free way, their instruments, the process trees of
 those instruments, and their act on the two carriers with the helper prepared at both sides and forgotten
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 08:00 Pacific: "Yes, and yes, this is awesome" (RULING of 08:01):
 1. ways of different pairs that meet make the mark of the pair;
 2. each way's instruments may take any free way as their partner.
 The author's ruling of 2026-11-30 06:42 (RULING of 06:45): a process includes a steered tree of the instruments, the
 partner's records read for the steering and then forgotten. This seat's meeting identities (APFSib.Meeting): the
 making of the mark of the pair is the parity reading on the corners. The builder's pass 305 (APFOne.TreeMix): a
 process tree acting on a mixture number by number. This seat's two pairs side by side (APFSib.TwoPairs).
status: DEFINITIONS. A SUPPLIED world. Two readings are taken here and named; neither is a theorem:
 (R1) each number's situation is the one world's situation of a pair whose carrier holds it, the free way of the
      moment standing as its partner, as ruling 2 allows;
 (R2) a meeting of any two of the three numbers is to be had at every situation, and leaves every situation as it
      was. The ruling of 2026-11-19 has ways meet when they arrive at one place with one heading; that the world
      brings them there and back is taken here, not proved.
statement:
 1. W3, M8: the corners of three numbers, in the order first carrier, helper, second carrier; matrices on them.
 2. side: the side of the number i at a corner.
 3. onWay: a matrix on one number acting on its factor of the three, the other two left as they were.
 4. meetK: the mark of the pair made by a meeting of the numbers i and j, on its record b: the corners where their
    sides agree (b true) or differ (b false) kept, the others sent to nought.
 5. Inst8: an instrument on the three numbers: its branches, a map of each, and the next situation of each.
 6. JAct: what can be done at a situation of the three numbers: an instrument of the one world on any one number, or
    a meeting of any two.
 7. jsem: each such act as an instrument on the three numbers.
 8. Tree8: a process tree of such instruments.
 9. leafN8, leafK8: a process tree's leaves, and the map along each, the first rightmost.
 10. helperIn: the two carriers' corners into the three numbers', the helper at both of its sides, at one over the
     root of two.
 11. readHelper: the three numbers' corners back to the carriers', the helper read at side h.
 12. carrierK, carrierChan: along each leaf and each last side of the helper, the map on the two carriers; and the
     channel they give, the helper's last side forgotten.
 13. leafShareJ, leafNumJ, jmixQ, jmixU, jmixAct: a process tree acting on a mixture of joints of the two carriers,
     joint by joint, as pass 305's act does number by number.
 14. meetProcs: the processes of the two pairs' joint fragment, the process trees from s0.
note: The helper is the first pair's partner way; the free way is the second pair's. By ruling 2, every instrument
 takes the free way of the moment as its partner, so the three numbers' maps act on three factors, and the free way's
 records are read for the steering and then forgotten, as in the one world. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoPairsSideBySideTheirJointFragmentPairsOfLabelledTreesEachRunOnItsOwnCarriersFactorAndTheCompositeOfTheTwoPairs

set_option autoImplicit false

open Matrix APFSib.Fragment APFSib.Steering

namespace APFSib.MeetWorld

/-- 1. The corners of three numbers: the first carrier's side and the helper's, then the second carrier's. -/
abbrev W3 : Type := (Fin 2 × Fin 2) × Fin 2

/-- 1. A matrix on the corners of three numbers. -/
abbrev M8 : Type := Matrix W3 W3 ℂ

/-- 2. The side of the number `i` at a corner: 0 the first carrier, 1 the helper, 2 the second carrier. -/
def side (i : Fin 3) (x : W3) : Fin 2 := ![x.1.1, x.1.2, x.2] i

/-- 3. A matrix on one number, acting on that number's factor of the three, the other two left as they were. -/
noncomputable def onWay (i : Fin 3) (K : M2) : M8 :=
  Matrix.of fun x y => K (side i x) (side i y) * if ∀ k : Fin 3, k ≠ i → side k x = side k y then 1 else 0

/-- 4. The mark of the pair made by a meeting of the numbers `i` and `j`, on its record `b`: the corners where
their sides agree (`b` true) or differ (`b` false) are kept, the others sent to nought. -/
noncomputable def meetK (i j : Fin 3) (b : Bool) : M8 :=
  Matrix.diagonal fun x => if decide (side i x = side j x) = b then 1 else 0

/-- 5. An instrument on the three numbers: its branches, the map of each, and the next situation of each. -/
structure Inst8 (J : Type) : Type where
  n : ℕ
  K : Fin n → M8
  next : Fin n → J

variable {S : Type} {A : S → Type}

/-- 6. What can be done at a situation of the three numbers: an instrument of the one world on any one number, at
that number's situation, or a meeting of any two numbers. -/
abbrev JAct (A : S → Type) (s : Fin 3 → S) : Type :=
  (Σ i : Fin 3, A (s i)) ⊕ {p : Fin 3 × Fin 3 // p.1 ≠ p.2}

/-- 7. Each act as an instrument on the three numbers. An instrument of the one world on the number `i` acts on its
factor, and moves its situation alone. A meeting of `i` and `j` reads the mark of the pair, record true at branch 0,
and leaves every situation as it was. -/
noncomputable def jsem (sem : ∀ s, A s → Inst S) : (s : Fin 3 → S) → JAct A s → Inst8 (Fin 3 → S)
  | s, .inl a => ⟨(sem (s a.1) a.2).n, fun j => onWay a.1 ((sem (s a.1) a.2).K j),
      fun j => Function.update s a.1 ((sem (s a.1) a.2).next j)⟩
  | s, .inr p => ⟨2, fun k => meetK p.1.1 p.1.2 (decide (k = 0)), fun _ => s⟩

/-- 8. A process tree of instruments on the three numbers: done, or an instrument with a process tree at each
branch's next situation. -/
inductive Tree8 {J : Type} (B : J → Type) (isem : ∀ s, B s → Inst8 J) : J → Type where
  | done (s : J) : Tree8 B isem s
  | step (s : J) (b : B s) (child : (j : Fin (isem s b).n) → Tree8 B isem ((isem s b).next j)) : Tree8 B isem s

variable {J : Type} {B : J → Type} {isem : ∀ s, B s → Inst8 J}

/-- 9. The number of a process tree's leaves. -/
def leafN8 : {s : J} → Tree8 B isem s → ℕ
  | _, .done _ => 1
  | _, .step _ _ child => ∑ j, leafN8 (child j)

/-- 9. The map along each leaf: the branch maps met along it, taken in turn, the first rightmost. -/
def leafK8 : {s : J} → (t : Tree8 B isem s) → Fin (leafN8 t) → M8
  | _, .done _ => fun _ => 1
  | _, .step s b child => fun l =>
      leafK8 (child ((finSigmaFinEquiv (n := fun j => leafN8 (child j))).symm l).1)
        ((finSigmaFinEquiv (n := fun j => leafN8 (child j))).symm l).2 *
      (isem s b).K ((finSigmaFinEquiv (n := fun j => leafN8 (child j))).symm l).1

/-- 10. The two carriers' corners taken into the three numbers', the helper at both of its sides, at one over the
root of two. -/
noncomputable def helperIn : Matrix W3 (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun x y => if x.1.1 = y.1 ∧ x.2 = y.2 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0

/-- 11. The three numbers' corners taken back to the two carriers', the helper read at side `h`. -/
def readHelper (h : Fin 2) : Matrix (Fin 2 × Fin 2) W3 ℂ :=
  Matrix.of fun y x => if x.1.1 = y.1 ∧ x.2 = y.2 ∧ x.1.2 = h then 1 else 0

/-- 12. Along each leaf and each last side of the helper, the map on the two carriers: the helper prepared at both
sides, the leaf's map, and the helper read. The index is a leaf and the helper's last side. -/
noncomputable def carrierK {s : J} (t : Tree8 B isem s) (q : Fin (leafN8 t * 2)) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  readHelper (finProdFinEquiv.symm q).2 * leafK8 t (finProdFinEquiv.symm q).1 * helperIn

/-- 12. The channel a process tree gives the two carriers, the helper's last side forgotten. -/
noncomputable def carrierChan {s : J} (t : Tree8 B isem s) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ q, carrierK t q * ρ * (carrierK t q)ᴴ

/-- 13. A joint of weight one, kept for where no joint is found. -/
def jone : APFPaper6.TwoWays.Joint2 := (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)

open Classical in
/-- 13. The share of a joint's weight that a carriers' map leaves, read as a rational at least nought where it is
one, and nought otherwise. Here `x` is what the map leaves of the joint's four complex numbers. -/
noncomputable def leafShareJ (x : Fin 2 × Fin 2 → ℂ) (v : APFPaper6.TwoWays.Joint2) : ℚ :=
  if h : ∃ r : ℚ, 0 ≤ r ∧ (r : ℝ) * (APFSib.JointBridge.jweight v : ℝ) = ∑ c, Complex.normSq (x c) then
    Classical.choose h else 0

open Classical in
/-- 13. A joint of weight other than nought whose four complex numbers `x` is a multiple of, where there is one,
and `jone` otherwise. -/
noncomputable def leafNumJ (x : Fin 2 × Fin 2 → ℂ) : APFPaper6.TwoWays.Joint2 :=
  if h : ∃ u : APFPaper6.TwoWays.Joint2, APFSib.JointBridge.jweight u ≠ 0 ∧ ∃ c : ℂ, x = c • APFSib.Place.toC u then
    Classical.choose h else jone

/-- 13. The weight each joint of a mixture and each carriers' map of a tree are given, before the total is taken
out. -/
noncomputable def jmixQ {s : J} (t : Tree8 B isem s) (σ : APFSib.JointBridge.JMix)
    (k : Fin (σ.1 * (leafN8 t * 2))) : ℚ :=
  (σ.2.1 (finProdFinEquiv.symm k).1).1 *
    leafShareJ (carrierK t (finProdFinEquiv.symm k).2 *ᵥ APFSib.Place.toC (σ.2.1 (finProdFinEquiv.symm k).1).2)
      (σ.2.1 (finProdFinEquiv.symm k).1).2

/-- 13. The joint each joint of a mixture is sent to by each carriers' map of a tree. -/
noncomputable def jmixU {s : J} (t : Tree8 B isem s) (σ : APFSib.JointBridge.JMix)
    (k : Fin (σ.1 * (leafN8 t * 2))) : APFPaper6.TwoWays.Joint2 :=
  leafNumJ (carrierK t (finProdFinEquiv.symm k).2 *ᵥ APFSib.Place.toC (σ.2.1 (finProdFinEquiv.symm k).1).2)

/-- 13. A process tree acting on a mixture of joints of the two carriers, joint by joint: each joint goes by each
carriers' map to what the map leaves of it, weighed by its weight in the mixture times the map's share of its
weight. The weights are divided by their total, and where the total is nought the mixture is left as it is. -/
noncomputable def jmixAct {s : J} (t : Tree8 B isem s) (σ : APFSib.JointBridge.JMix) : APFSib.JointBridge.JMix :=
  if hT : 0 < ∑ k, jmixQ t σ k then
    ⟨σ.1 * (leafN8 t * 2), fun k => (jmixQ t σ k / ∑ k, jmixQ t σ k, jmixU t σ k),
      ⟨fun k => ⟨div_nonneg (mul_nonneg (σ.2.2.1 _).1 (by
          unfold leafShareJ
          split_ifs with h
          · exact (Classical.choose_spec h).1
          · exact le_refl 0)) hT.le, by
          dsimp only
          unfold jmixU leafNumJ
          split_ifs with h
          · exact (Classical.choose_spec h).1
          · decide⟩,
        by
          dsimp only
          simp only [div_eq_mul_inv, ← Finset.sum_mul]
          exact mul_inv_cancel₀ hT.ne'⟩⟩
  else σ

/-- 14. The processes of the two pairs' joint fragment, measured at the two carriers' situations at `s0`: the
process trees of the world of two pairs with meetings from `s0`, each acting joint by joint. -/
noncomputable def meetProcs (sem : ∀ s, A s → Inst S) (s0 : Fin 3 → S) :
    APFTarget.Processes (APFSib.TwoPairs.pairFragment A sem (s0 0) A sem (s0 2)) where
  Pr := Tree8 (JAct A) (jsem sem) s0
  act := fun t σ => jmixAct t σ

end APFSib.MeetWorld
